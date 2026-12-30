// SPDX-License-Identifier: MIT
//! Standalone untrusted certificate generator exporting bit-exact `(mantissa, exponent)`
//! pairs (`v = m * 2^e`) for all `64 x 10 = 640` Carbajo (2001) fresh-MOX Chebyshev
//! conductivity coefficients (`x_stoich = 0.02`, `p_porosity = 0.05`, `bu = 0.0`) into
//! `rocq/theories/MoxKCoeffs.v`.
//!
//! # Role in the Verification Stack
//! `export_mox_k` is intentionally outside the Layer 1 TCB: it computes degree-9
//! Chebyshev panels via DCT-II projection over 10 Gauss-Chebyshev nodes using pure-Rust
//! `libm` (`default-features = false`, yielding identical bits across macOS/Linux and
//! x86_64/arm64), checks every `(m, e)` roundtrip via `libm::ldexp`, and emits
//! `rocq/theories/MoxKCoeffs.v` with a SHA-256 header. `L1_6_ChebyshevClosures.v` then
//! independently proves via `coq-interval` + Flocq that all 640 exported dyadic values
//! satisfy the `<= 1e-12` analytic enclosure and `<= 1e-8 K` temperature bound.
//!
//! # Usage
//! ```text
//! cargo run --manifest-path scripts/export_mox_k/Cargo.toml            # regenerate
//! cargo run --manifest-path scripts/export_mox_k/Cargo.toml -- --check # streaming CI drift check
//! ```

use std::fmt::Write as _;
use std::fs::File;
use std::io::{self, BufWriter, Read, Write as _};
use std::path::PathBuf;
use std::process::ExitCode;

use sha2::{Digest, Sha256};

// - constants section                                                                - //

/// Nominal oxygen-to-metal stoichiometry deviation `x` (`O/M = 2 - x`).
const X_STOICH: f64 = 0.02;
/// Nominal fresh MOX fuel fractional porosity.
const P_POROSITY: f64 = 0.05;
/// Number of uniform temperature panels partitioning `[T_MIN, T_MAX]`.
const N_PANELS: usize = 64;
/// Number of Chebyshev coefficients per panel (degree `9` + `1`).
const DEG_P1: usize = 10;
/// Lower temperature bound of the tabulated MOX conductivity domain (in Kelvin).
const T_MIN: f64 = 298.15;
/// Upper temperature bound of the tabulated MOX conductivity domain (in Kelvin).
const T_MAX: f64 = 3100.0;

// - functions section                                                                - //

/// Evaluates the analytic Carbajo (2001) fresh-MOX thermal conductivity correlation
/// (`x_stoich = 0.02`, `p_porosity = 0.05`, zero burnup) in exact IEEE-754 `f64` order.
fn eval_mox_k_analytic(t_k: f64) -> f64 {
    let f_por = (1.0 - P_POROSITY) / (1.0 + 2.0 * P_POROSITY);
    let a_x = (57.0 / 20.0) * X_STOICH + (7.0 / 200.0);
    let c_x = (-143.0 / 200_000.0) * X_STOICH + (143.0 / 500_000.0);
    let phonon = (11_579.0 / 10_000.0) / (a_x + c_x * t_k);
    let elec =
        234_340_000_000.0 * libm::exp(-16_350.0 / t_k) / (t_k * t_k * libm::sqrt(t_k));
    (phonon + elec) * f_por
}

/// Decomposes any finite `f64` into exact integer `(m, e)` such that `v == m * 2^e`.
fn f64_to_exact_dyadic(v: f64) -> (i64, i32) {
    assert!(v.is_finite(), "expected finite f64, got {v}");
    let bits = v.to_bits();
    let sign: i64 = if (bits >> 63) != 0 { -1 } else { 1 };
    let exp_bits = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1_u64 << 52) - 1);
    if exp_bits == 0 {
        // Subnormal (or signed zero): fixed exponent -1074 with no implicit leading 1 bit.
        if frac == 0 {
            return (0, 0);
        }
        (sign * (frac as i64), -1074)
    } else {
        // Normal IEEE-754 binary64: restore implicit leading 1 bit and remove bias + 52.
        let mant = ((1_u64 << 52) | frac) as i64;
        (sign * mant, exp_bits - 1023 - 52)
    }
}

/// Evaluates `m * 2^e` back to `f64` and verifies exact bit equality (up to `-0.0` vs `+0.0`).
fn verify_roundtrip(v: f64, m: i64, e: i32) {
    if v == 0.0 {
        assert_eq!(m, 0);
        return;
    }
    let recon = libm::ldexp(m as f64, e);
    assert_eq!(
        v.to_bits(),
        recon.to_bits(),
        "dyadic roundtrip mismatch for {v:e}: ({m}, {e}) -> {recon:e}"
    );
}

/// Computes the lowercase hexadecimal SHA-256 digest of the 640 little-endian `f64`
/// coefficients without materializing an intermediate byte buffer.
fn sha256_coeffs_hex(coeffs: &[[f64; DEG_P1]; N_PANELS]) -> String {
    let mut hasher = Sha256::new();
    for row in coeffs {
        for &c in row {
            hasher.update(c.to_le_bytes());
        }
    }
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for b in digest {
        let _ = write!(hex, "{b:02x}");
    }
    hex
}

/// Streaming byte comparator for `--check` mode.
///
/// Implements [`io::Write`] over a single fixed 4 KiB stack buffer so [`write_mox_k_v`]
/// streams rendered bytes directly against the existing `rocq/theories/MoxKCoeffs.v` on
/// disk without materializing whole-file copies in heap memory. Once a mismatch is seen
/// it short-circuits remaining reads; [`Self::finish`] additionally verifies EOF so
/// trailing bytes on disk cannot escape detection.
struct CompareWriter<R> {
    reader: R,
    buf: [u8; 4096],
    matched: bool,
}

impl<R: Read> CompareWriter<R> {
    fn new(reader: R) -> Self {
        Self {
            reader,
            buf: [0_u8; 4096],
            matched: true,
        }
    }

    /// Ensures the file has no trailing bytes beyond what was written.
    fn finish(mut self) -> io::Result<bool> {
        if !self.matched {
            return Ok(false);
        }
        let mut extra = [0_u8; 1];
        Ok(self.reader.read(&mut extra)? == 0)
    }
}

impl<R: Read> io::Write for CompareWriter<R> {
    fn write(&mut self, mut data: &[u8]) -> io::Result<usize> {
        let total = data.len();
        if !self.matched {
            return Ok(total);
        }
        while !data.is_empty() {
            let want = data.len().min(self.buf.len());
            let mut got = 0;
            while got < want {
                let n = self.reader.read(&mut self.buf[got..want])?;
                if n == 0 {
                    self.matched = false;
                    return Ok(total);
                }
                got += n;
            }
            if self.buf[..want] != data[..want] {
                self.matched = false;
                return Ok(total);
            }
            data = &data[want..];
        }
        Ok(total)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Computes exact `coeffs[p][k]` by projecting [`eval_mox_k_analytic`] onto `T_0..T_9`
/// via Gauss-Chebyshev quadrature (DCT-II) across all 64 uniform temperature panels.
///
/// Precomputes the 10 Gauss-Chebyshev nodes `x_j = cos(pi * (j + 0.5) / 10)` and the
/// `10 x 10` cosine matrix `cos_table[k][j] = cos(pi * k * (j + 0.5) / 10)` once (100
/// `libm::cos` calls instead of 6,400), then applies discrete orthogonality scaling
/// (`1/10` for `k = 0`, `2/10` for `k >= 1`) per panel.
fn build_coeffs_exact() -> [[f64; DEG_P1]; N_PANELS] {
    let mut coeffs = [[0.0_f64; DEG_P1]; N_PANELS];
    let dt = (T_MAX - T_MIN) / 64.0;
    let pi = core::f64::consts::PI;
    // Precompute the 10 Gauss-Chebyshev nodes and the 10x10 DCT-II cosine matrix
    // once so the 64-panel loop performs 100 `libm::cos` calls instead of 6,400.
    let mut nodes = [0.0_f64; DEG_P1];
    let mut cos_table = [[0.0_f64; DEG_P1]; DEG_P1];
    for (j, slot) in nodes.iter_mut().enumerate() {
        let jf = f64::from(u32::try_from(j).unwrap_or(0));
        *slot = libm::cos(pi * (jf + 0.5) / 10.0);
    }
    for (k, row) in cos_table.iter_mut().enumerate() {
        let kf = f64::from(u32::try_from(k).unwrap_or(0));
        for (j, slot) in row.iter_mut().enumerate() {
            let jf = f64::from(u32::try_from(j).unwrap_or(0));
            *slot = libm::cos(pi * kf * (jf + 0.5) / 10.0);
        }
    }
    for (seg, seg_c) in coeffs.iter_mut().enumerate() {
        let sf = f64::from(u32::try_from(seg).unwrap_or(0));
        let a = T_MIN + sf * dt;
        let b = if seg + 1 == N_PANELS { T_MAX } else { a + dt };
        let mid = f64::midpoint(a, b);
        let half = 0.5 * (b - a);
        let mut fvals = [0.0_f64; DEG_P1];
        for j in 0..DEG_P1 {
            let t = (mid + half * nodes[j]).clamp(T_MIN, T_MAX);
            fvals[j] = eval_mox_k_analytic(t);
        }
        // Discrete cosine transform (DCT-II) projecting samples onto `T_0..T_9`.
        for (k, ck) in seg_c.iter_mut().enumerate() {
            let mut sum = 0.0_f64;
            for (j, &fv) in fvals.iter().enumerate() {
                sum += fv * cos_table[k][j];
            }
            *ck = if k == 0 { 0.1 * sum } else { 0.2 * sum };
        }
    }
    coeffs
}

/// Evaluates a degree-9 Chebyshev panel at mapped coordinate `u in [-1, 1]` using
/// Clenshaw's backward recurrence.
fn eval_clenshaw(c: &[f64; DEG_P1], u: f64) -> f64 {
    let two_u = 2.0 * u;
    let mut b1 = 0.0_f64;
    let mut b2 = 0.0_f64;
    for &ck in c[1..].iter().rev() {
        let b0 = two_u * b1 - b2 + ck;
        b2 = b1;
        b1 = b0;
    }
    u * b1 - b2 + c[0]
}

/// Streams the generated `rocq/theories/MoxKCoeffs.v` module containing exact dyadic
/// `(m, e)` pairs, the SHA-256 digest header, and structural length lemmas into `out`.
fn write_mox_k_v<W: io::Write>(
    out: &mut W,
    coeffs: &[[f64; DEG_P1]; N_PANELS],
    digest: &str,
) -> io::Result<()> {
    writeln!(out, "(* SPDX-License-Identifier: MIT *)")?;
    writeln!(
        out,
        "(* ========================================================================== *)"
    )?;
    writeln!(
        out,
        "(* GENERATED FILE — do not edit by hand.                                      *)"
    )?;
    writeln!(
        out,
        "(* Source : Carbajo (2001) fresh-MOX Chebyshev table (scripts/export_mox_k)   *)"
    )?;
    writeln!(
        out,
        "(* State  : x_stoich = 0.02, p_porosity = 0.05, bu_gwd_thm = 0.0              *)"
    )?;
    writeln!(
        out,
        "(* Domain : [298.15, 3100.0] K, 64 uniform panels, degree 9 (10 coeffs/panel) *)"
    )?;
    writeln!(out, "(* SHA256 (640 x f64 LE bytes): {digest} *)")?;
    writeln!(
        out,
        "(* Regenerate via: cargo run --manifest-path scripts/export_mox_k/Cargo.toml  *)"
    )?;
    writeln!(
        out,
        "(* ========================================================================== *)"
    )?;
    writeln!(out)?;
    writeln!(out, "From Stdlib Require Import Utf8 ZArith List.")?;
    writeln!(out, "Import ListNotations.")?;
    writeln!(out, "Open Scope Z_scope.")?;
    writeln!(out)?;
    writeln!(
        out,
        "(* Exact IEEE-754 binary64 encoding: (m, e) represents m * 2^e bit-for-bit. *)"
    )?;
    writeln!(
        out,
        "Definition mox_k_panels_dyadic : list (list (Z * Z)) := ["
    )?;
    for (p, row) in coeffs.iter().enumerate() {
        write!(out, "  [ ")?;
        for (k, &v) in row.iter().enumerate() {
            let (m, e) = f64_to_exact_dyadic(v);
            verify_roundtrip(v, m, e);
            let sep = if k + 1 == DEG_P1 { " " } else { "; " };
            if m < 0 && e < 0 {
                write!(out, "(({m}), ({e})){sep}")?;
            } else if m < 0 {
                write!(out, "(({m}), {e}){sep}")?;
            } else if e < 0 {
                write!(out, "({m}, ({e})){sep}")?;
            } else {
                write!(out, "({m}, {e}){sep}")?;
            }
        }
        let end = if p + 1 == N_PANELS { " ]" } else { " ];" };
        writeln!(out, "{end}")?;
    }
    writeln!(out, "].")?;
    writeln!(out)?;
    writeln!(
        out,
        "Lemma mox_k_coeffs_panel_count : length mox_k_panels_dyadic = 64%nat."
    )?;
    writeln!(out, "Proof. reflexivity. Qed.")?;
    writeln!(out)?;
    writeln!(out, "Lemma mox_k_coeffs_all_len10 :")?;
    writeln!(
        out,
        "  Forall (λ row, length row = 10%nat) mox_k_panels_dyadic."
    )?;
    writeln!(out, "Proof. repeat constructor. Qed.")?;
    Ok(())
}

// - main section                                                                     - //

/// Builds and cross-checks the 64x10 coefficient table against [`eval_mox_k_analytic`],
/// then either checks `rocq/theories/MoxKCoeffs.v` for drift (`--check`) or rewrites it.
fn main() -> ExitCode {
    let check_only = std::env::args().skip(1).any(|arg| arg == "--check");
    let coeffs = build_coeffs_exact();

    // Cross-check Chebyshev Clenshaw evaluation against the analytic correlation.
    let dt = (T_MAX - T_MIN) / 64.0;
    for (seg, seg_coeffs) in coeffs.iter().enumerate().take(N_PANELS) {
        let sf = seg as f64;
        let a = T_MIN + sf * dt;
        let b = if seg + 1 == N_PANELS { T_MAX } else { a + dt };
        for frac in [0.1_f64, 0.37_f64, 0.5_f64, 0.73_f64, 0.9_f64] {
            let t = a + frac * (b - a);
            let u = (2.0 * t - (a + b)) / (b - a);
            let got = eval_clenshaw(seg_coeffs, u);
            let want = eval_mox_k_analytic(t);
            assert!(
                (got - want).abs() <= 1.0e-12,
                "panel {seg} mismatch at T={t}: {got} vs {want}"
            );
        }
    }

    let digest = sha256_coeffs_hex(&coeffs);
    let out_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../rocq/theories/MoxKCoeffs.v");

    if check_only {
        let file = match File::open(&out_path) {
            Ok(file) => file,
            Err(err) => {
                eprintln!("FAIL: cannot read {}: {err}", out_path.display());
                return ExitCode::FAILURE;
            }
        };
        let mut cmp = CompareWriter::new(file);
        if let Err(err) = write_mox_k_v(&mut cmp, &coeffs, &digest) {
            eprintln!("FAIL: cannot compare {}: {err}", out_path.display());
            return ExitCode::FAILURE;
        }
        let is_fresh = match cmp.finish() {
            Ok(ok) => ok,
            Err(err) => {
                eprintln!("FAIL: cannot finish reading {}: {err}", out_path.display());
                return ExitCode::FAILURE;
            }
        };
        if !is_fresh {
            eprintln!(
                "FAIL: {} drifted from Carbajo (2001) generator (expected sha256={digest}); \
                 regenerate via `cargo run --manifest-path scripts/export_mox_k/Cargo.toml`",
                out_path.display()
            );
            return ExitCode::FAILURE;
        }
        println!(
            "PASS: {} is fresh (64 panels x 10 coeffs, sha256={digest})",
            out_path.display()
        );
        return ExitCode::SUCCESS;
    }

    let file = match File::create(&out_path) {
        Ok(file) => file,
        Err(err) => {
            eprintln!("FAIL: cannot create {}: {err}", out_path.display());
            return ExitCode::FAILURE;
        }
    };
    let mut writer = BufWriter::new(file);
    if let Err(err) = write_mox_k_v(&mut writer, &coeffs, &digest) {
        eprintln!("FAIL: cannot write {}: {err}", out_path.display());
        return ExitCode::FAILURE;
    }
    if let Err(err) = writer.flush() {
        eprintln!("FAIL: cannot flush {}: {err}", out_path.display());
        return ExitCode::FAILURE;
    }
    println!(
        "Wrote {} (64 panels x 10 coeffs, sha256={digest})",
        out_path.display()
    );
    ExitCode::SUCCESS
}

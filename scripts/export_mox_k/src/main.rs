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

use std::fmt::{self, Write as _};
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

/// CLI usage text printed on `--help`/`-h` (stdout).
const USAGE: &str = "\
Usage: export-mox-k [OPTIONS]

Exports 64x10 Carbajo (2001) fresh-MOX Chebyshev coefficients into
rocq/theories/MoxKCoeffs.v.

Options:
  --check       Verify byte-for-byte freshness without modifying the output file
  -h, --help    Print this help message and exit

Exit codes:
  0  Success (or --help)
  1  I/O error
  2  Unknown command-line argument
  3  Numerical verification or drift mismatch (--check)";

// - enumerations section                                                             - //

/// Typed errors mapped to CLI exit codes (`1` I/O, `2` usage, `3` numerical/drift).
#[derive(Debug)]
enum MoxError {
    /// Invalid or unknown command-line argument (exit `2`).
    Usage(String),
    /// Non-finite value, roundtrip mismatch, or Clenshaw error > 1e-12 (exit `3`).
    Numerical(String),
    /// Output file drifted from the generator output in `--check` mode (exit `3`).
    Drift(String),
    /// Filesystem I/O failure with action and path context (exit `1`).
    Io {
        action: &'static str,
        path: PathBuf,
        source: io::Error,
    },
}

impl MoxError {
    /// Returns the documented process exit code for this error variant.
    fn exit_code(&self) -> ExitCode {
        match self {
            Self::Io { .. } => ExitCode::from(1),
            Self::Usage(_) => ExitCode::from(2),
            Self::Numerical(_) | Self::Drift(_) => ExitCode::from(3),
        }
    }
}

impl fmt::Display for MoxError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Usage(msg) | Self::Numerical(msg) | Self::Drift(msg) => {
                write!(f, "{msg}")
            }
            Self::Io {
                action,
                path,
                source,
            } => write!(f, "cannot {action} {}: {source}", path.display()),
        }
    }
}

impl std::error::Error for MoxError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io { source, .. } => Some(source),
            Self::Usage(_) | Self::Numerical(_) | Self::Drift(_) => None,
        }
    }
}

/// Parsed CLI action for `export-mox-k`.
enum CliAction {
    /// Print help text to stdout and exit `0`.
    Help,
    /// Generate or check freshness depending on `check_only`.
    Run { check_only: bool },
}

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
fn f64_to_exact_dyadic(v: f64) -> Result<(i64, i32), MoxError> {
    if !v.is_finite() {
        return Err(MoxError::Numerical(format!("expected finite f64, got {v}")));
    }
    let bits = v.to_bits();
    let sign: i64 = if (bits >> 63) != 0 { -1 } else { 1 };
    let exp_bits = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1_u64 << 52) - 1);
    if exp_bits == 0 {
        // Subnormal (or signed zero): fixed exponent -1074 with no implicit leading 1 bit.
        if frac == 0 {
            return Ok((0, 0));
        }
        Ok((sign * (frac as i64), -1074))
    } else {
        // Normal IEEE-754 binary64: restore implicit leading 1 bit and remove bias + 52.
        let mant = ((1_u64 << 52) | frac) as i64;
        Ok((sign * mant, exp_bits - 1023 - 52))
    }
}

/// Evaluates `m * 2^e` back to `f64` and verifies exact bit equality (up to `-0.0` vs `+0.0`).
fn verify_roundtrip(v: f64, m: i64, e: i32) -> Result<(), MoxError> {
    if v == 0.0 {
        if m != 0 {
            return Err(MoxError::Numerical(format!(
                "dyadic roundtrip mismatch for zero: expected m=0, got m={m}"
            )));
        }
        return Ok(());
    }
    let recon = libm::ldexp(m as f64, e);
    if v.to_bits() != recon.to_bits() {
        return Err(MoxError::Numerical(format!(
            "dyadic roundtrip mismatch for {v:e}: ({m}, {e}) -> {recon:e}"
        )));
    }
    Ok(())
}

/// Converts and roundtrip-checks all 640 coefficients as exact dyadic `(m, e)` pairs.
fn encode_coeffs_dyadic(
    coeffs: &[[f64; DEG_P1]; N_PANELS],
) -> Result<[[(i64, i32); DEG_P1]; N_PANELS], MoxError> {
    let mut dyadic = [[(0_i64, 0_i32); DEG_P1]; N_PANELS];
    for (row, out_row) in coeffs.iter().zip(dyadic.iter_mut()) {
        for (&v, slot) in row.iter().zip(out_row.iter_mut()) {
            let (m, e) = f64_to_exact_dyadic(v)?;
            verify_roundtrip(v, m, e)?;
            *slot = (m, e);
        }
    }
    Ok(dyadic)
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
    dyadic: &[[(i64, i32); DEG_P1]; N_PANELS],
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
    for (p, row) in dyadic.iter().enumerate() {
        write!(out, "  [ ")?;
        for (k, &(m, e)) in row.iter().enumerate() {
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

/// Parses CLI flags, accepting `--check`, `-h`, and `--help`.
fn parse_args() -> Result<CliAction, MoxError> {
    let mut check_only = false;
    for arg in std::env::args().skip(1) {
        match arg.as_str() {
            "-h" | "--help" => return Ok(CliAction::Help),
            "--check" => check_only = true,
            other => {
                return Err(MoxError::Usage(format!(
                    "unknown argument '{other}' (try --help)"
                )));
            }
        }
    }
    Ok(CliAction::Run { check_only })
}

/// Builds, verifies, and checks or writes `rocq/theories/MoxKCoeffs.v`.
fn run() -> Result<String, MoxError> {
    let check_only = match parse_args()? {
        CliAction::Help => return Ok(USAGE.to_owned()),
        CliAction::Run { check_only } => check_only,
    };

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
            if (got - want).abs() > 1.0e-12 {
                return Err(MoxError::Numerical(format!(
                    "panel {seg} mismatch at T={t}: {got} vs {want}"
                )));
            }
        }
    }

    let dyadic = encode_coeffs_dyadic(&coeffs)?;
    let digest = sha256_coeffs_hex(&coeffs);
    let out_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../rocq/theories/MoxKCoeffs.v");

    if check_only {
        let file = File::open(&out_path).map_err(|source| MoxError::Io {
            action: "read",
            path: out_path.clone(),
            source,
        })?;
        let mut cmp = CompareWriter::new(file);
        write_mox_k_v(&mut cmp, &dyadic, &digest).map_err(|source| MoxError::Io {
            action: "compare",
            path: out_path.clone(),
            source,
        })?;
        let is_fresh = cmp.finish().map_err(|source| MoxError::Io {
            action: "finish reading",
            path: out_path.clone(),
            source,
        })?;
        if !is_fresh {
            return Err(MoxError::Drift(format!(
                "{} drifted from Carbajo (2001) generator (expected sha256={digest}); \
                 regenerate via `cargo run --manifest-path scripts/export_mox_k/Cargo.toml`",
                out_path.display()
            )));
        }
        return Ok(format!(
            "PASS: {} is fresh (64 panels x 10 coeffs, sha256={digest})",
            out_path.display()
        ));
    }

    let file = File::create(&out_path).map_err(|source| MoxError::Io {
        action: "create",
        path: out_path.clone(),
        source,
    })?;
    let mut writer = BufWriter::new(file);
    write_mox_k_v(&mut writer, &dyadic, &digest).map_err(|source| MoxError::Io {
        action: "write",
        path: out_path.clone(),
        source,
    })?;
    writer.flush().map_err(|source| MoxError::Io {
        action: "flush",
        path: out_path.clone(),
        source,
    })?;
    Ok(format!(
        "Wrote {} (64 panels x 10 coeffs, sha256={digest})",
        out_path.display()
    ))
}

/// Builds and cross-checks the 64x10 coefficient table against [`eval_mox_k_analytic`],
/// then either checks `rocq/theories/MoxKCoeffs.v` for drift (`--check`) or rewrites it.
fn main() -> ExitCode {
    match run() {
        Ok(msg) => {
            println!("{msg}");
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("FAIL: {err}");
            err.exit_code()
        }
    }
}

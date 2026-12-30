// SPDX-License-Identifier: MIT
//! Exports live `opgraph::ExprDag` roots (from the exact Rust mirrors checked against
//! local `.cu` kernels by `opgraph_equiv`) into `rocq/theories/OpgraphFlocqAst.v`,
//! stamped with a pure-Rust FIPS-180-4 SHA-256 provenance digest of the canonical DAG
//! sexprs.
//!
//! Usage:
//!   cargo run --manifest-path opgraph/Cargo.toml --bin export_opgraph_flocq
//!   cargo run --manifest-path opgraph/Cargo.toml --bin export_opgraph_flocq -- --check

use std::fmt::{self, Write as _};
use std::fs;
use std::io;
use std::path::PathBuf;
use std::process::ExitCode;

use atome_opgraph::{
    OpgraphError, Real64, cmfd_fission_mirror, cmfd_scale_copy_mirror, with_fresh_arena,
};

// - constants section                                                                - //

/// FIPS-180-4 SHA-256 initial hash values `H_0..H_7`.
const SHA256_H0: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

/// FIPS-180-4 SHA-256 round constants `K_0..K_63`.
const SHA256_K: [u32; 64] = [
    0x428a_2f98,
    0x7137_4491,
    0xb5c0_fbcf,
    0xe9b5_dba5,
    0x3956_c25b,
    0x59f1_11f1,
    0x923f_82a4,
    0xab1c_5ed5,
    0xd807_aa98,
    0x1283_5b01,
    0x2431_85be,
    0x550c_7dc3,
    0x72be_5d74,
    0x80de_b1fe,
    0x9bdc_06a7,
    0xc19b_f174,
    0xe49b_69c1,
    0xefbe_4786,
    0x0fc1_9dc6,
    0x240c_a1cc,
    0x2de9_2c6f,
    0x4a74_84aa,
    0x5cb0_a9dc,
    0x76f9_88da,
    0x983e_5152,
    0xa831_c66d,
    0xb003_27c8,
    0xbf59_7fc7,
    0xc6e0_0bf3,
    0xd5a7_9147,
    0x06ca_6351,
    0x1429_2967,
    0x27b7_0a85,
    0x2e1b_2138,
    0x4d2c_6dfc,
    0x5338_0d13,
    0x650a_7354,
    0x766a_0abb,
    0x81c2_c92e,
    0x9272_2c85,
    0xa2bf_e8a1,
    0xa81a_664b,
    0xc24b_8b70,
    0xc76c_51a3,
    0xd192_e819,
    0xd699_0624,
    0xf40e_3585,
    0x106a_a070,
    0x19a4_c116,
    0x1e37_6c08,
    0x2748_774c,
    0x34b0_bcb5,
    0x391c_0cb3,
    0x4ed8_aa4a,
    0x5b9c_ca4f,
    0x682e_6ff3,
    0x748f_82ee,
    0x78a5_636f,
    0x84c8_7814,
    0x8cc7_0208,
    0x90be_fffa,
    0xa450_6ceb,
    0xbef9_a3f7,
    0xc671_78f2,
];

/// Expected NIST FIPS-180-4 SHA-256 digest of `"abc"`.
const SHA256_ABC_HEX: &str =
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";

/// CLI usage text printed on `--help`/`-h` (stdout) and referenced on usage errors.
const USAGE: &str = "\
Usage: export_opgraph_flocq [OPTIONS]

Exports live opgraph ExprDag roots into rocq/theories/OpgraphFlocqAst.v.

Options:
  --check       Verify byte-for-byte freshness without modifying the output file
  -h, --help    Print this help message and exit

Exit codes:
  0  Success (or --help)
  1  I/O or AST emission error
  2  Unknown command-line argument
  3  SHA-256 self-test mismatch or output drift (--check)";

// - enumerations section                                                             - //

/// Typed errors mapped to CLI exit codes (`1` emit/I/O, `2` usage, `3` drift/self-test).
#[derive(Debug)]
enum BinError {
    /// Invalid or unknown command-line argument (exit `2`).
    Usage(String),
    /// SHA-256 self-test failure or `--check` drift mismatch (exit `3`).
    Drift(String),
    /// Error returned by `atome_opgraph` during Rocq AST emission (exit `1`).
    Emit(OpgraphError),
    /// Filesystem I/O failure with action and path context (exit `1`).
    Io {
        action: &'static str,
        path: PathBuf,
        source: io::Error,
    },
}

impl BinError {
    /// Returns the documented process exit code for this error variant.
    fn exit_code(&self) -> ExitCode {
        match self {
            Self::Emit(_) | Self::Io { .. } => ExitCode::from(1),
            Self::Usage(_) => ExitCode::from(2),
            Self::Drift(_) => ExitCode::from(3),
        }
    }
}

impl fmt::Display for BinError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Usage(msg) => write!(f, "{msg}"),
            Self::Drift(msg) => write!(f, "{msg}"),
            Self::Emit(err) => write!(f, "failed to emit opgraph ASTs: {err}"),
            Self::Io {
                action,
                path,
                source,
            } => write!(f, "cannot {action} {}: {source}", path.display()),
        }
    }
}

impl std::error::Error for BinError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Emit(err) => Some(err),
            Self::Io { source, .. } => Some(source),
            Self::Usage(_) | Self::Drift(_) => None,
        }
    }
}

impl From<OpgraphError> for BinError {
    fn from(err: OpgraphError) -> Self {
        Self::Emit(err)
    }
}

/// Parsed CLI action for `export_opgraph_flocq`.
enum CliAction {
    /// Print help text to stdout and exit `0`.
    Help,
    /// Export or check freshness depending on `check_only`.
    Run { check_only: bool },
}

// - structures section                                                               - //

/// Exported kernel expression paired with its canonical `ExprDag` s-expression and
/// generated Rocq `op_expr` term.
struct ExportedAst {
    /// Rocq `Definition` name.
    rocq_name: &'static str,
    /// One-line provenance comment describing the source mirror and inputs.
    doc: &'static str,
    /// Canonical topological `ExprDag` s-expression used for SHA-256 provenance.
    sexpr: String,
    /// Valid Rocq `op_expr` term (with `let` sharing for multi-parent nodes).
    rocq_term: String,
}

// - digest section                                                                   - //

/// Pure-Rust FIPS-180-4 SHA-256 over `data`, returning 32 raw digest bytes.
fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    let bit_len = u64::try_from(data.len()).unwrap_or(0).wrapping_mul(8);
    let mut padded = Vec::with_capacity(data.len() + 72);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0x00);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    let mut h = SHA256_H0;
    let mut w = [0_u32; 64];
    for chunk in padded.as_chunks::<64>().0 {
        for (i, slot) in w.iter_mut().take(16).enumerate() {
            let off = i * 4;
            *slot = u32::from_be_bytes([
                chunk[off],
                chunk[off + 1],
                chunk[off + 2],
                chunk[off + 3],
            ]);
        }
        for i in 16..64 {
            let s0 =
                w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 =
                w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let big_s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(big_s1)
                .wrapping_add(ch)
                .wrapping_add(SHA256_K[i])
                .wrapping_add(w[i]);
            let big_s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = big_s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = [0_u8; 32];
    for (i, word) in h.iter().enumerate() {
        let bytes = word.to_be_bytes();
        out[i * 4..i * 4 + 4].copy_from_slice(&bytes);
    }
    out
}

/// Returns the lowercase hexadecimal FIPS-180-4 SHA-256 digest of `data`.
fn sha256_hex(data: &[u8]) -> String {
    let digest = sha256_bytes(data);
    let mut hex = String::with_capacity(64);
    for b in digest {
        let _ = write!(hex, "{b:02x}");
    }
    hex
}

// - export section                                                                   - //

/// Records all 4 live kernel `ExprDag` roots using isolated `with_fresh_arena` sessions.
fn collect_kernel_asts() -> Result<Vec<ExportedAst>, OpgraphError> {
    let mut asts = Vec::with_capacity(4);

    // 1. cmfd_scale_copy_mirror (1 lane: alpha, s0)
    asts.push(with_fresh_arena(
        || -> Result<ExportedAst, OpgraphError> {
            let alpha = Real64::input("alpha", 1.75);
            let src = [Real64::input("s0", 4.0)];
            let dst = cmfd_scale_copy_mirror(alpha, &src);
            Ok(ExportedAst {
                rocq_name: "ast_cmfd_scale_copy",
                doc: "cmfd_scale_copy_mirror (1 lane: alpha, s0)",
                sexpr: dst[0].sexpr(),
                rocq_term: dst[0].to_flocq_rocq()?,
            })
        },
    )?);

    // 2 & 3. cmfd_fission_mirror (1 cell, 2 groups: y[0] and y[1])
    let (fiss_y0, fiss_y1) = with_fresh_arena(|| {
        let vols = [Real64::input("vol", 1.5)];
        let prod = [Real64::input("prod0", 0.04), Real64::input("prod1", 0.12)];
        let emit = [Real64::input("emit0", 0.99), Real64::input("emit1", 0.01)];
        let x = [
            Real64::input("x0", 1.2),
            Real64::input("x1", 0.1),
            Real64::input("x2", 0.8),
            Real64::input("x3", 0.05),
        ];
        let y = cmfd_fission_mirror(1, 2, &vols, &prod, &emit, &x);
        let y0_ast = ExportedAst {
            rocq_name: "ast_cmfd_fission_y0",
            doc: "cmfd_fission_mirror (1-cell 2-group fission step, y[0])",
            sexpr: y[0].sexpr(),
            rocq_term: y[0].to_flocq_rocq()?,
        };
        let y1_ast = ExportedAst {
            rocq_name: "ast_cmfd_fission_y1",
            doc: "cmfd_fission_mirror (1-cell 2-group fission step, y[1])",
            sexpr: y[1].sexpr(),
            rocq_term: y[1].to_flocq_rocq()?,
        };
        Ok::<(ExportedAst, ExportedAst), OpgraphError>((y0_ast, y1_ast))
    })?;
    asts.push(fiss_y0);
    asts.push(fiss_y1);

    // 4. Horner FMA polynomial step matching `fma_poly_generic` in Layer 2.
    asts.push(with_fresh_arena(
        || -> Result<ExportedAst, OpgraphError> {
            let a = Real64::input("a", 2.5);
            let b = Real64::input("b", -0.75);
            let c = Real64::input("c", 0.5);
            let x = Real64::input("x", 1.25);
            let res = x.fma(x.fma(a, b), c);
            Ok(ExportedAst {
                rocq_name: "ast_fma_horner_step",
                doc: "Horner FMA step x.fma(x.fma(a, b), c) matching fma_poly_generic",
                sexpr: res.sexpr(),
                rocq_term: res.to_flocq_rocq()?,
            })
        },
    )?);

    Ok(asts)
}

/// Computes the provenance SHA-256 over all canonical DAG s-expressions in order.
fn compute_provenance_sha256(asts: &[ExportedAst]) -> String {
    let mut buf = String::new();
    for ast in asts {
        let _ = writeln!(buf, "{}={}", ast.rocq_name, ast.sexpr);
    }
    sha256_hex(buf.as_bytes())
}

/// Formats an exact 80-column canonical Rocq section banner (`(* --- ... --- *)`).
fn rocq_banner(section_title: &str) -> String {
    let dashes = 69_usize.saturating_sub(section_title.len());
    format!("(* --- {section_title} {} *)", "-".repeat(dashes))
}

/// Indents every line of `term` by two spaces for readable Rocq definitions.
fn indent_two(term: &str) -> String {
    let mut out = String::new();
    for (i, line) in term.lines().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        out.push_str("  ");
        out.push_str(line);
    }
    out
}

/// Renders the complete `rocq/theories/OpgraphFlocqAst.v` file content.
fn render_opgraph_flocq_v(asts: &[ExportedAst], digest: &str) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "(* SPDX-License-Identifier: MIT *)");
    let _ = writeln!(
        out,
        "(* ========================================================================== *)"
    );
    let _ = writeln!(
        out,
        "(* GENERATED FILE -- do not edit by hand.                                     *)"
    );
    let _ = writeln!(
        out,
        "(* Source : opgraph live ExprDag mirrors (export_opgraph_flocq)               *)"
    );
    let _ = writeln!(out, "(* SHA256 (canonical ExprDag sexprs): {digest} *)");
    let _ = writeln!(
        out,
        "(* Regenerate via: make export-opgraph-flocq                                  *)"
    );
    let _ = writeln!(
        out,
        "(* ========================================================================== *)"
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "From Stdlib Require Import Reals ZArith Lra Lia List String."
    );
    let _ = writeln!(
        out,
        "From Flocq Require Import Core.Core Core.Defs IEEE754.BinarySingleNaN IEEE754.Binary IEEE754.Bits."
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "Import ListNotations.");
    let _ = writeln!(out, "Open Scope Z_scope.");
    let _ = writeln!(out);

    let _ = writeln!(out, "{}", rocq_banner("ast syntax section"));
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Inductive op_expr : Type :=
  | EVar : string -> op_expr
  | EConst : Z -> Z -> op_expr
  | EAdd : op_expr -> op_expr -> op_expr
  | ESub : op_expr -> op_expr -> op_expr
  | EMul : op_expr -> op_expr -> op_expr
  | EDiv : op_expr -> op_expr -> op_expr
  | ENeg : op_expr -> op_expr
  | EFma : op_expr -> op_expr -> op_expr -> op_expr
  | EAbs : op_expr -> op_expr
  | ESqrt : op_expr -> op_expr
  | EMax : op_expr -> op_expr -> op_expr
  | EMin : op_expr -> op_expr -> op_expr."
    );
    let _ = writeln!(out);

    let _ = writeln!(out, "{}", rocq_banner("semantics section"));
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Fixpoint eval_real (env : string -> R) (e : op_expr) : R :=
  match e with
  | EVar s => env s
  | EConst m k => F2R (Float radix2 m k)
  | EAdd a b => (eval_real env a + eval_real env b)%R
  | ESub a b => (eval_real env a - eval_real env b)%R
  | EMul a b => (eval_real env a * eval_real env b)%R
  | EDiv a b => (eval_real env a / eval_real env b)%R
  | ENeg a => (- eval_real env a)%R
  | EFma a b c => (eval_real env a * eval_real env b + eval_real env c)%R
  | EAbs a => Rabs (eval_real env a)
  | ESqrt a => sqrt (eval_real env a)
  | EMax a b => Rmax (eval_real env a) (eval_real env b)
  | EMin a b => Rmin (eval_real env a) (eval_real env b)
  end."
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Definition is_dyadic_binary64 (m k : Z) : Prop :=
  generic_format radix2 (FLT_exp (-1074) 53) (F2R (Float radix2 m k)) /\\
  Z.abs m < 2 ^ 53 /\\
  -1074 <= k <= 971."
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Definition rnd64 (x : R) : R :=
  round radix2 (FLT_exp (-1074) 53) ZnearestE x.

(* Real-valued IEEE-754 binary64 rounding semantics matching Layer 1
   `round radix2 (FLT_exp (-1074) 53) ZnearestE`. Preserves single-rounding
   `EFma` (`rnd64 (a * b + c)`) versus unfused `EAdd (EMul a b) c`
   (`rnd64 (rnd64 (a * b) + c)`). *)
Fixpoint eval_rnd (env : string -> R) (e : op_expr) : R :=
  match e with
  | EVar s => env s
  | EConst m k => F2R (Float radix2 m k)
  | EAdd a b => rnd64 (eval_rnd env a + eval_rnd env b)%R
  | ESub a b => rnd64 (eval_rnd env a - eval_rnd env b)%R
  | EMul a b => rnd64 (eval_rnd env a * eval_rnd env b)%R
  | EDiv a b => rnd64 (eval_rnd env a / eval_rnd env b)%R
  | ENeg a => (- eval_rnd env a)%R
  | EFma a b c =>
      rnd64 (eval_rnd env a * eval_rnd env b + eval_rnd env c)%R
  | EAbs a => Rabs (eval_rnd env a)
  | ESqrt a => rnd64 (sqrt (eval_rnd env a))
  | EMax a b => Rmax (eval_rnd env a) (eval_rnd env b)
  | EMin a b => Rmin (eval_rnd env a) (eval_rnd env b)
  end."
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Fixpoint op_expr_consts_binary64 (e : op_expr) : Prop :=
  match e with
  | EVar _ => True
  | EConst m k => is_dyadic_binary64 m k
  | EAdd a b | ESub a b | EMul a b | EDiv a b
  | EMax a b | EMin a b =>
      op_expr_consts_binary64 a /\\ op_expr_consts_binary64 b
  | EFma a b c =>
      op_expr_consts_binary64 a /\\
      op_expr_consts_binary64 b /\\
      op_expr_consts_binary64 c
  | ENeg a | EAbs a | ESqrt a =>
      op_expr_consts_binary64 a
  end."
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "#[local] Definition b64_prec_gt_0 : (0 < 53)%Z := eq_refl.
#[local] Definition b64_prec_lt_emax : (53 < 1024)%Z := eq_refl.

Definition b64_default_nan : binary64 := proj1_sig default_nan_pl64.

Definition b64_const (m k : Z) : binary64 :=
  binary_normalize 53 1024 b64_prec_gt_0 b64_prec_lt_emax mode_NE m k false.

(* IEEE-754 binary64 evaluation under round-to-nearest-even for the core
   algebraic subset (Bplus, Bminus, Bmult, Bdiv, Bfma, Bopp, Babs, Bsqrt). *)
Fixpoint eval_b64 (env : string -> binary64) (e : op_expr) : binary64 :=
  match e with
  | EVar s => env s
  | EConst m k => b64_const m k
  | EAdd a b => b64_plus mode_NE (eval_b64 env a) (eval_b64 env b)
  | ESub a b => b64_minus mode_NE (eval_b64 env a) (eval_b64 env b)
  | EMul a b => b64_mult mode_NE (eval_b64 env a) (eval_b64 env b)
  | EDiv a b => b64_div mode_NE (eval_b64 env a) (eval_b64 env b)
  | ENeg a => b64_opp (eval_b64 env a)
  | EFma a b c =>
      b64_fma mode_NE (eval_b64 env a) (eval_b64 env b) (eval_b64 env c)
  | EAbs a => b64_abs (eval_b64 env a)
  | ESqrt a => b64_sqrt mode_NE (eval_b64 env a)
  | EMax _ _ | EMin _ _ => b64_default_nan
  end."
    );
    let _ = writeln!(out);

    let _ = writeln!(out, "{}", rocq_banner("exported kernel asts section"));
    let _ = writeln!(out);
    for ast in asts {
        let _ = writeln!(out, "(* {} *)", ast.doc);
        let _ = writeln!(out, "Definition {} : op_expr :=", ast.rocq_name);
        let _ = writeln!(out, "{}.", indent_two(&ast.rocq_term));
        let _ = writeln!(out);
    }

    let names = asts
        .iter()
        .map(|a| a.rocq_name)
        .collect::<Vec<_>>()
        .join("; ");
    let _ = writeln!(out, "Definition all_opgraph_asts : list op_expr :=");
    let _ = writeln!(out, "  [{names}].");
    let _ = writeln!(out);

    let _ = writeln!(out, "{}", rocq_banner("theorems section"));
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Lemma is_dyadic_binary64_intro :
  forall m k : Z,
    Z.abs m < 2 ^ 53 ->
    -1074 <= k <= 971 ->
    is_dyadic_binary64 m k.
Proof.
  intros m k Hm Hk.
  unfold is_dyadic_binary64.
  split; [| split; [exact Hm | exact Hk]].
  apply generic_format_FLT.
  apply (FLT_spec _ _ _ _ (Float radix2 m k)).
  - reflexivity.
  - simpl. exact Hm.
  - simpl. lia.
Qed.

Theorem opgraph_flocq_ast_count :
  List.length all_opgraph_asts = 4%nat.
Proof.
  reflexivity.
Qed.

Theorem opgraph_all_consts_binary64_format :
  Forall op_expr_consts_binary64 all_opgraph_asts.
Proof.
  unfold all_opgraph_asts,
    ast_cmfd_scale_copy,
    ast_cmfd_fission_y0,
    ast_cmfd_fission_y1,
    ast_fma_horner_step.
  simpl.
  repeat (exact I || (apply is_dyadic_binary64_intro; lia) || split || constructor).
Qed.

Theorem opgraph_cmfd_scale_copy_real_eq :
  forall env,
    eval_real env ast_cmfd_scale_copy =
    (env \"alpha\"%string * env \"s0\"%string)%R.
Proof.
  intro env.
  reflexivity.
Qed.

Theorem opgraph_cmfd_fission_y1_eq_neg2_y0 :
  forall env,
    eval_real env ast_cmfd_fission_y1 =
    (-2 * eval_real env ast_cmfd_fission_y0)%R.
Proof.
  intro env.
  unfold eval_real, ast_cmfd_fission_y1, ast_cmfd_fission_y0, F2R.
  simpl.
  lra.
Qed.

Theorem opgraph_cmfd_scale_copy_rnd_format :
  forall env,
    generic_format radix2 (FLT_exp (-1074) 53)
      (eval_rnd env ast_cmfd_scale_copy).
Proof.
  intro env.
  unfold eval_rnd, ast_cmfd_scale_copy, rnd64.
  apply generic_format_round.
  - apply FLT_exp_valid. exact eq_refl.
  - apply valid_rnd_N.
Qed.

Theorem opgraph_fma_horner_rnd_format :
  forall env,
    generic_format radix2 (FLT_exp (-1074) 53)
      (eval_rnd env ast_fma_horner_step).
Proof.
  intro env.
  unfold eval_rnd, ast_fma_horner_step, rnd64.
  apply generic_format_round.
  - apply FLT_exp_valid. exact eq_refl.
  - apply valid_rnd_N.
Qed."
    );
    out
}

// - main section                                                                     - //

/// Parses CLI flags, accepting `--check`, `-h`, and `--help`.
fn parse_args() -> Result<CliAction, BinError> {
    let mut check_only = false;
    for arg in std::env::args().skip(1) {
        match arg.as_str() {
            "-h" | "--help" => return Ok(CliAction::Help),
            "--check" => check_only = true,
            other => {
                return Err(BinError::Usage(format!(
                    "unknown argument '{other}' (try --help)"
                )));
            }
        }
    }
    Ok(CliAction::Run { check_only })
}

/// Runs the CLI action and returns the stdout message on success.
fn run() -> Result<String, BinError> {
    let check_only = match parse_args()? {
        CliAction::Help => return Ok(USAGE.to_owned()),
        CliAction::Run { check_only } => check_only,
    };

    let abc = sha256_hex(b"abc");
    if abc != SHA256_ABC_HEX {
        return Err(BinError::Drift(format!(
            "SHA-256 self-test mismatch: got {abc}, expected {SHA256_ABC_HEX}"
        )));
    }

    let asts = collect_kernel_asts()?;
    let digest = compute_provenance_sha256(&asts);
    let expected = render_opgraph_flocq_v(&asts, &digest);

    let out_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../rocq/theories/OpgraphFlocqAst.v");

    if check_only {
        let actual = fs::read_to_string(&out_path).map_err(|source| BinError::Io {
            action: "read",
            path: out_path.clone(),
            source,
        })?;
        if actual != expected {
            return Err(BinError::Drift(format!(
                "{} drifted from live opgraph ExprDag mirrors \
                 (expected sha256={digest}); regenerate via \
                 `make export-opgraph-flocq`",
                out_path.display()
            )));
        }
        return Ok(format!(
            "PASS: {} is fresh ({} ASTs, sha256={digest})",
            out_path.display(),
            asts.len()
        ));
    }

    fs::write(&out_path, expected).map_err(|source| BinError::Io {
        action: "write",
        path: out_path.clone(),
        source,
    })?;
    Ok(format!(
        "Wrote {} ({} ASTs, sha256={digest})",
        out_path.display(),
        asts.len()
    ))
}

/// Regenerates `rocq/theories/OpgraphFlocqAst.v` or checks byte-for-byte freshness
/// when invoked with `--check`.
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

// ------------------------------------------------------------------------------------ //
// - tests section                                                                    - //
// ------------------------------------------------------------------------------------ //

#[cfg(test)]
mod tests {
    use super::*;

    /// Verifies pure-Rust FIPS-180-4 SHA-256 against the standard `"abc"` test vector.
    #[test]
    fn sha256_matches_abc_vector() {
        assert_eq!(sha256_hex(b"abc"), SHA256_ABC_HEX);
    }
}

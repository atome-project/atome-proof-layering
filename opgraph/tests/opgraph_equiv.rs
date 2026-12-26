// SPDX-License-Identifier: MIT
//! Integration tests compiling local CUDA `.cu` kernels (`cram16_batched.cu`,
//! `cmfd_resident.cu`) against `opgraph/cpp/expr_dag.h` via `clang++` with
//! `-std=c++20 -O2 -ffp-contract=off -Wall -Wextra -Werror` and verifying:
//!
//! 1. Bit-for-bit canonical topological DAG equality (`sexpr`) and concrete
//!    branch-decision trace parity (`branch_trace`) against pure Rust mirrors.
//! 2. CTA arrival-order invariance across all `24` `S_4` (`grid=4`) and `16`
//!    `grid=6` schedules driven by the reusable `CtaPool` in `opgraph_harness.cpp`.
//! 3. Negative-mutation sensitivity (`3` toy + `3` live `.cu` mirror faults + `1`
//!    branch-trace divergence = `7/7` caught).

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "integration tests assert compilation and exact canonical DAG equality"
)]

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Mutex, OnceLock, PoisonError};
use std::time::SystemTime;

use atome_opgraph::{
    Real64, blocked_dot3_mirror, branch_trace, cmfd_fission_mirror,
    cmfd_scale_copy_mirror, cmfd_scale_mirror, cram16_batched_ipf_mirror,
    with_fresh_arena,
};

// - functions section                                                                - //

/// Returns `true` when `bin` exists and is strictly newer than every `source`.
fn binary_is_fresh(bin: &Path, sources: &[PathBuf]) -> bool {
    let Ok(bin_mtime) = std::fs::metadata(bin).and_then(|m| m.modified()) else {
        return false;
    };
    sources.iter().all(|src| {
        std::fs::metadata(src)
            .and_then(|m| m.modified())
            .is_ok_and(|src_mtime: SystemTime| bin_mtime >= src_mtime)
    })
}

/// Compiles `opgraph/cpp/opgraph_harness.cpp` once per test binary (or reuses the
/// existing binary when newer than all headers and local `.cu` kernel sources).
fn build_harness() -> PathBuf {
    static BIN: OnceLock<PathBuf> = OnceLock::new();
    BIN.get_or_init(|| {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let kernels = root.join("cpp/kernels");
        assert!(
            kernels.is_dir(),
            "local CUDA kernels not found at {}",
            kernels.display()
        );
        let build_dir = root.join("build");
        std::fs::create_dir_all(&build_dir).expect("create opgraph/build");
        let bin = build_dir.join("opgraph_harness");
        let cpp = root.join("cpp/opgraph_harness.cpp");
        let inc_cpp = root.join("cpp");
        let sources = [
            cpp.clone(),
            inc_cpp.join("expr_dag.h"),
            kernels.join("cram16_batched.cu"),
            kernels.join("cmfd_resident.cu"),
        ];
        if binary_is_fresh(&bin, &sources) {
            return bin;
        }
        let status = Command::new("clang++")
            .args([
                "-std=c++20",
                "-O2",
                "-ffp-contract=off",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-pthread",
            ])
            .arg("-I")
            .arg(&inc_cpp)
            .arg("-I")
            .arg(&kernels)
            .arg(&cpp)
            .arg("-o")
            .arg(&bin)
            .status()
            .expect("invoke clang++");
        assert!(status.success(), "clang++ compilation failed");
        bin
    })
    .clone()
}

/// Executes `opgraph_harness <subcmd>` once per test binary and caches parsed
/// `OUT`, `MUT`, `META`, and `TRACE` lines in a deterministic key-value map.
fn run_cpp(subcmd: &str) -> BTreeMap<String, String> {
    static CACHE: OnceLock<Mutex<BTreeMap<String, BTreeMap<String, String>>>> =
        OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(BTreeMap::new()));
    let mut guard = cache.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some(cached) = guard.get(subcmd) {
        return cached.clone();
    }
    let bin = build_harness();
    let out = Command::new(&bin)
        .arg(subcmd)
        .output()
        .expect("run opgraph_harness");
    assert!(
        out.status.success(),
        "opgraph_harness {subcmd} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = String::from_utf8(out.stdout).expect("utf8 stdout");
    let mut map = BTreeMap::new();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("OUT ") {
            let (name, expr) = rest.split_once(' ').expect("OUT line format");
            map.insert(name.to_owned(), expr.to_owned());
        } else if let Some(rest) = line.strip_prefix("MUT ") {
            let (name, val) = rest.split_once('=').expect("MUT line format");
            map.insert(format!("MUT:{name}"), val.to_owned());
        } else if let Some(rest) = line.strip_prefix("META ") {
            map.insert("META".to_owned(), rest.to_owned());
        } else if let Some(rest) = line.strip_prefix("TRACE ") {
            let (name, trace) = rest.split_once(' ').expect("TRACE line format");
            map.insert(format!("TRACE:{name}"), trace.to_owned());
        }
    }
    guard.insert(subcmd.to_owned(), map.clone());
    map
}

// ------------------------------------------------------------------------------------ //
// - tests section                                                                    - //
// ------------------------------------------------------------------------------------ //

/// Checks that all 6 outputs of unmodified `cram16_batched_ipf_f64` produce DAGs
/// bit-identical to `cram16_batched_ipf_mirror`.
#[test]
fn opgraph_cram16_matches_unmodified_cu() {
    let got = run_cpp("cram16");
    with_fresh_arena(|| {
        let row_ptr = [0, 1, 3, 5];
        let col_idx = [0, 0, 1, 1, 2];
        let vals = [
            -1.0e-3, 1.0e-3, -2.0e-3, 2.0e-3, -5.0e-4, -3.0e-3, 3.0e-3, -1.5e-3, 1.5e-3,
            -8.0e-4,
        ];
        let zone_vals: Vec<Real64> = vals
            .iter()
            .enumerate()
            .map(|(i, &v)| Real64::input(&format!("a{i}"), v))
            .collect();
        let dt_s = [Real64::input("dt0", 10.0), Real64::input("dt1", 25.0)];
        let inits = [1.0, 0.25, 0.05, 0.8, 0.4, 0.1];
        let n_init: Vec<Real64> = inits
            .iter()
            .enumerate()
            .map(|(i, &v)| Real64::input(&format!("n{i}"), v))
            .collect();
        let mirror = cram16_batched_ipf_mirror(
            2, 3, 5, &row_ptr, &col_idx, &zone_vals, &dt_s, &n_init,
        );
        let out_count = got.keys().filter(|k| k.starts_with("cram16_")).count();
        assert_eq!(out_count, mirror.len());
        for (i, r) in mirror.iter().enumerate() {
            let key = format!("cram16_{i}");
            assert_eq!(got[&key], r.sexpr(), "DAG mismatch on {key}");
        }
        assert_eq!(
            got["TRACE:cram16"],
            branch_trace(),
            "branch-decision trace mismatch on cram16"
        );
    });
    println!("[opgraph] cram16_batched.cu: 6/6 output DAGs + branch trace bit-identical");
}

/// Checks full branch-path coverage and exact branch-decision trace parity across
/// `dev_cmag_safe`, partial pivoting, zero-entry skip, `dev_cdiv_smith`, and `clamp_neg`.
#[test]
fn opgraph_cram16_all_branches_and_trace_match() {
    let got = run_cpp("cram16_branches");
    with_fresh_arena(|| {
        let row_ptr = [0, 2, 4, 5];
        let col_idx = [0, 1, 0, 1, 2];
        let vals = [0.0, 1.0, 50.0, -2.0, -1.0];
        let zone_vals: Vec<Real64> = vals
            .iter()
            .enumerate()
            .map(|(i, &v)| Real64::input(&format!("a{i}"), v))
            .collect();
        let dt_s = [Real64::input("dt0", 1.0)];
        let inits = [-1.0, 0.5, 0.25];
        let n_init: Vec<Real64> = inits
            .iter()
            .enumerate()
            .map(|(i, &v)| Real64::input(&format!("n{i}"), v))
            .collect();
        let mirror = cram16_batched_ipf_mirror(
            1, 3, 5, &row_ptr, &col_idx, &zone_vals, &dt_s, &n_init,
        );
        let out_count = got.keys().filter(|k| k.starts_with("cram16b_")).count();
        assert_eq!(out_count, mirror.len());
        for (i, r) in mirror.iter().enumerate() {
            let key = format!("cram16b_{i}");
            assert_eq!(got[&key], r.sexpr(), "DAG mismatch on {key}");
        }
        let trace = branch_trace();
        assert_eq!(
            got["TRACE:cram16_branches"], trace,
            "branch-decision trace mismatch on cram16_branches"
        );
        for tok in ["<T", "<F", "=T", "=F", ">T", ">F", "GT", "GF"] {
            assert!(
                trace.contains(tok),
                "expected branch token {tok} missing from trace: {trace}"
            );
        }
    });
    println!(
        "[opgraph] cram16_branches: 3/3 DAGs + full branch trace (<T/<F/=T/=F/>T/>F/GT/GF) identical"
    );
}

/// Checks that unmodified `cmfd_fission_f64` (16 outputs) plus `cmfd_scale_copy_f64` and
/// `cmfd_scale_f64` (8 outputs) match their Rust mirrors DAG-for-DAG.
#[test]
fn opgraph_cmfd_fission_and_scale_match_unmodified_cu() {
    let fiss = run_cpp("cmfd_fission");
    with_fresh_arena(|| {
        let vols: Vec<Real64> = (0..4)
            .map(|i| Real64::input(&format!("v{i}"), 1.0 + 0.25 * f64::from(i)))
            .collect();
        let prod: Vec<Real64> = (0..8)
            .map(|i| Real64::input(&format!("p{i}"), 0.1 + 0.05 * f64::from(i)))
            .collect();
        let emit: Vec<Real64> = (0..8)
            .map(|i| Real64::input(&format!("e{i}"), if i % 2 == 0 { 0.7 } else { 0.3 }))
            .collect();
        let x: Vec<Real64> = (0..16)
            .map(|i| Real64::input(&format!("x{i}"), 0.5 + 0.1 * f64::from(i)))
            .collect();
        let ym = cmfd_fission_mirror(4, 2, &vols, &prod, &emit, &x);
        for (i, r) in ym.iter().enumerate() {
            let key = format!("fiss_{i}");
            assert_eq!(fiss[&key], r.sexpr(), "DAG mismatch on {key}");
        }
    });

    let sc = run_cpp("cmfd_scale");
    with_fresh_arena(|| {
        let alpha = Real64::input("alpha", 1.75);
        let src: Vec<Real64> = (0..4)
            .map(|i| Real64::input(&format!("s{i}"), 1.0 + 0.5 * f64::from(i)))
            .collect();
        let mut xs: Vec<Real64> = (0..4)
            .map(|i| Real64::input(&format!("x{i}"), 2.0 - 0.25 * f64::from(i)))
            .collect();
        let dst = cmfd_scale_copy_mirror(alpha, &src);
        cmfd_scale_mirror(alpha, &mut xs);
        for i in 0..4 {
            assert_eq!(sc[&format!("scopy_{i}")], dst[i].sexpr());
            assert_eq!(sc[&format!("scale_{i}")], xs[i].sexpr());
        }
    });
    println!(
        "[opgraph] cmfd_resident.cu fission (16) + scale/scale_copy (8): 24/24 DAGs bit-identical"
    );
}

/// Checks CTA arrival-order independence for `coarse_dot3_last_block` across all 24 `S_4`
/// permutations (`grid=4`) and 16 `grid=6` schedules, matching `blocked_dot3_mirror`.
#[test]
fn opgraph_cmfd_dot3_permuted_schedule_matches_blocked_dot3() {
    let got = run_cpp("cmfd_dot3_permuted");
    assert_eq!(got["META"], "s4_perms=24 grid6_perms=16");
    with_fresh_arena(|| {
        let a: Vec<Real64> = (0..1024)
            .map(|i| Real64::input(&format!("a{i}"), 0.01 * f64::from(i + 1)))
            .collect();
        let b: Vec<Real64> = (0..1024)
            .map(|i| Real64::input(&format!("b{i}"), 0.02 * f64::from(i + 1)))
            .collect();
        let want = blocked_dot3_mirror(&a, &b);
        assert_eq!(got["dot4_aa"], want[0].sexpr(), "dot4_aa DAG mismatch");
        assert_eq!(got["dot4_ab"], want[1].sexpr(), "dot4_ab DAG mismatch");
        assert_eq!(got["dot4_bb"], want[2].sexpr(), "dot4_bb DAG mismatch");
    });
    println!(
        "[opgraph] cmfd_resident.cu coarse_dot3_last_block: 24/24 S_4 + 16/16 grid=6 perms identical to blocked_dot3"
    );
}

/// Checks exact C++ <-> Rust serialization parity for `fma`, `max`, `min`, `*=`, and `/=`.
#[test]
fn opgraph_extra_ops_fma_max_min_assign_match_cpp() {
    let got = run_cpp("ops_extra");
    with_fresh_arena(|| {
        let a = Real64::input("a", 2.0);
        let b = Real64::input("b", 3.0);
        let c = Real64::input("c", 5.0);
        let mut r = a.fma(b, c);
        r *= a.max(b);
        r /= b.min(c);
        assert_eq!(got["ops_extra"], r.sexpr(), "ops_extra DAG mismatch");
    });
    println!("[opgraph] extra ops (fma, max, min, *=, /=): bit-identical C++ <-> Rust");
}

/// Verifies all `7` negative-mutation / sensitivity checks: `3` toy DAG faults, `3` live
/// `.cu` mirror mutations (swapped operands and reversed inter-block summation), and `1`
/// branch-trace divergence check.
#[test]
fn opgraph_negative_mutations_are_caught() {
    let got = run_cpp("neg_mutations");
    assert_eq!(got["MUT:swapped_mul"], "CAUGHT");
    assert_eq!(got["MUT:reassociated_add"], "CAUGHT");
    assert_eq!(got["MUT:arrival_order_dot"], "CAUGHT");

    // 1. cmfd_scale_f64: swap operand order (alpha * v instead of v * alpha).
    let sc = run_cpp("cmfd_scale");
    with_fresh_arena(|| {
        let alpha = Real64::input("alpha", 1.75);
        let mut xs: Vec<Real64> = (0..4)
            .map(|i| Real64::input(&format!("x{i}"), 2.0 - 0.25 * f64::from(i)))
            .collect();
        for v in &mut xs {
            *v = alpha * *v;
        }
        assert_ne!(
            sc["scale_0"],
            xs[0].sexpr(),
            "swapped cmfd_scale operand must be caught"
        );
    });

    // 2. cmfd_fission_f64: swap scalar constant order (q * -2.0 instead of -2.0 * q).
    let fiss = run_cpp("cmfd_fission");
    with_fresh_arena(|| {
        let vols: Vec<Real64> = (0..4)
            .map(|i| Real64::input(&format!("v{i}"), 1.0 + 0.25 * f64::from(i)))
            .collect();
        let prod: Vec<Real64> = (0..8)
            .map(|i| Real64::input(&format!("p{i}"), 0.1 + 0.05 * f64::from(i)))
            .collect();
        let emit: Vec<Real64> = (0..8)
            .map(|i| Real64::input(&format!("e{i}"), if i % 2 == 0 { 0.7 } else { 0.3 }))
            .collect();
        let x: Vec<Real64> = (0..16)
            .map(|i| Real64::input(&format!("x{i}"), 0.5 + 0.1 * f64::from(i)))
            .collect();
        let mut ym = cmfd_fission_mirror(4, 2, &vols, &prod, &emit, &x);
        ym[1] = ym[0] * Real64::constant(-2.0);
        assert_ne!(
            fiss["fiss_1"],
            ym[1].sexpr(),
            "swapped cmfd_fission factor must be caught"
        );
    });

    // 3. coarse_dot3_last_block: reverse inter-block summation order.
    let dot = run_cpp("cmfd_dot3_permuted");
    with_fresh_arena(|| {
        let a: Vec<Real64> = (0..1024)
            .map(|i| Real64::input(&format!("a{i}"), 0.01 * f64::from(i + 1)))
            .collect();
        let b: Vec<Real64> = (0..1024)
            .map(|i| Real64::input(&format!("b{i}"), 0.02 * f64::from(i + 1)))
            .collect();
        let mut partials = Vec::with_capacity(4);
        for blk in 0..4_usize {
            let s = blk * 256;
            partials.push(blocked_dot3_mirror(&a[s..s + 256], &b[s..s + 256])[0]);
        }
        let mut rev_sum = Real64::constant(0.0);
        for p in partials.into_iter().rev() {
            rev_sum += p;
        }
        assert_ne!(
            dot["dot4_aa"],
            rev_sum.sexpr(),
            "reversed inter-block dot3 sum must be caught"
        );
    });

    // 4. Branch-trace sensitivity: flipped comparison outcome must alter branch trace.
    let base_trace = with_fresh_arena(|| {
        let a = Real64::input("a", 1.0);
        let b = Real64::input("b", 2.0);
        let _ = a < b;
        branch_trace()
    });
    let flipped_trace = with_fresh_arena(|| {
        let a = Real64::input("a", 3.0);
        let b = Real64::input("b", 2.0);
        let _ = a < b;
        branch_trace()
    });
    assert_ne!(
        base_trace, flipped_trace,
        "divergent branch outcome must change branch_trace()"
    );

    println!(
        "[opgraph] negative mutation tests: 3/3 toy + 3/3 live .cu mirror mutations + branch-trace divergence caught"
    );
}

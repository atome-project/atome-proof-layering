# atome-proof-layering

[![CI](https://github.com/atome-project/atome-proof-layering/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/atome-project/atome-proof-layering/actions/workflows/ci.yml)

**Zero-install audit:** browse the [CI workflow runs](https://github.com/atome-project/atome-proof-layering/actions/workflows/ci.yml) for Rocq proof replay, the 60-theorem `Print Assumptions` audit, 7 Kani harnesses, coefficient & `ExprDag` SHA-256 checks, `#[trusted]`/`unsafe {` locks, and the `creusot-replay` job (`ghcr.io/atome-project/creusot-why3:0.16`, awaiting initial public GHCR image publish; also runnable locally via `make layer2`).

A standalone repository demonstrating a three-layer formal verification methodology on a small, bounded scientific-computing problem: core numerical algorithms, Rust host control and SIMD loops, and CUDA C++20 kernels extracted from a coupled solver core.

See [`doc/PROBLEM.md`](doc/PROBLEM.md) for the exact benchmark problem specification and [`doc/ARCHITECTURE-GUIDE.md`](doc/ARCHITECTURE-GUIDE.md) for a visual walkthrough of how the three layers connect.

---

## Verification Layers

| Layer | Toolchain & Location | What Is Verified | Status |
| :--- | :--- | :--- | :--- |
| **Layer 1** | **Rocq 9.3.1** + **Flocq 4.2.2** + **Interval 4.11.5** (`rocq/`) | Unconditional IEEE-754 `error_N_FLT` rounding, Ozaki `i32`/`i64` non-overflow & `ldexp` reconstruction, TT-SVD projectors (+ concrete `proj_first_k`), Barlow `PAV` weighted `L2`-optimality & firm non-expansiveness, conditional Wilks screening (+ concrete `finite_uniform_prob`), `binary32` 2×2 Jacobi cast, degree-9 Chebyshev `k(T)` (`<= 1e-8 K`, including binary64 unit roundoff), permutation-invariant two-pass GPU reductions & SpMV, and `OpgraphFlocqAst.v` (`4` emitted `ExprDag` ASTs with `F2R` + `eval_rnd` + `eval_b64`) | **Proved** (`9` files, **`214 Qed.`**, `0 Admitted`, **`60/60`** headline theorems audited) |
| **Layer 2** | **Creusot 0.16 / Why3** + **Kani** (`layer2_rust/`) | Mode-safe `WithinGroupStorage`, terminating `CmfdController`, overflow-checked `BatchedLaneLayout`, lifetime-bound `SharedXsLease`, `mod witness` `ValidatedGrid` + zero-`#[trusted]` `FloatLookupOps`/`lookup_interval_clamped`, universal SIMD `Lane` congruence (`load`/`store` proved; `10` `#[trusted]` FP methods in `simd_lane`), and isolated hardware `simd_arch` (`Neon2Lane`/`Avx2Lane`, `16` `unsafe {` blocks, `0` `#[trusted]`) | **Proved** (**`68`** Creusot files = `34 + 34`, **`7/7`** Kani harnesses, **`9/9`** unit + **`10/10`** doc-tests) |
| **Layer 3** | **C++20** `-ffp-contract=off -Werror` symbolic `ExprDag` vs Rust mirrors (`opgraph/`) | Exact non-reassociating DAG equality (`16 B` packed `Node`/`Key` + side tables, `O(\|DAG\|)` canonicalization), branch-trace parity for `cram16_batched.cu` and `cmfd_resident.cu`, full-branch `cram16_branches`, `40` permuted CTA schedules via reusable `CtaPool`, `7/7` negative mutations caught, and mechanical `export_opgraph_flocq` emitter (`--check` SHA-256 drift gate) | **Verified** (`5` lib + `1` bin unit + `6` integration + `6` doc-tests) |

**Bridge semantics:** The Layer 1 ↔ Layer 2 ↔ Layer 3 connection is a CI-checked **traceability bijection** plus symbolic DAG/branch-trace parity, **not** a mechanized semantic refinement proof connecting Rocq terms to Rust/CUDA code.

**Layer 3 source binding:** `opgraph/cpp/opgraph_harness.cpp` textually includes the same `cram16_batched.cu` and `cmfd_resident.cu` sources, replacing `atome::f64` with `opgraph::Real64` and shimming CUDA builtins for host emulation. This is not a separately ported host mirror, but it also does not execute on a GPU.

**Schedule scope:** The 40 schedules comprise all 24 `S_4` arrival permutations at grid 4 plus 16 deterministic grid-6 schedules. They are order-invariance tests, not exhaustive concurrency verification; arbitrary-permutation invariance of the modeled two-pass reduction is proved separately in Layer 1 (`two_pass_reduction_cta_perm_independent`).

**Terminology:** `u` is binary64 unit roundoff (`2^-53`); `cram16` is a 16-pole Chebyshev Rational Approximation Method matrix exponential; `CmfdController` drives the coarse-mesh finite-difference acceleration loop; `SharedXsLease` borrows a read-only cross-section parameter table; `MoxKCoeffs.v` contains MOX thermal-conductivity Chebyshev coefficients.

**Scope:** Every artifact certifies floating-point error bounds, algebraic/projector properties, Rust memory/typestate/SIMD congruence, or symbolic expression-graph equivalence. Monolithic PDE/ODE discretization convergence, GPU compiler/hardware correctness, and regulatory certification are outside scope; see [`doc/TCB-BOUNDARIES.md`](doc/TCB-BOUNDARIES.md) for the complete trust matrix and mandatory caveats.

---

## Quick Start

```bash
make check-all           # Run every local verification check end-to-end
make fmt                 # Format Rust (rustfmt.toml) and C++20 (.clang-format)
make fmt-check           # Enforce formatting, SPDX headers, 32 UNSAFE & #[trusted]==10 banners
make check-trusted       # Lock #[trusted] (simd_lane=10, others=0) and unsafe { (simd_arch=16, others=0)
make doc-check           # Build rustdoc (-D warnings) across all crates & run 16 doc-tests
make rocq                # Build rocq/theories/*.v out-of-tree into rocq/_build/
make check-rocq-switch   # Verify 10/10 opam packages match rocq/atome-rocq.opam.switch
make check-axioms-strict # Fail closed on Admitted/admit./Abort./Axiom/Parameter/Conjecture
make check-assumptions   # Print Assumptions audit on all 60 headline Layer 1 theorems
make export-mox-k-check  # Streaming check: MoxKCoeffs.v matches Carbajo (2001) SHA-256
make export-opgraph-flocq-check # Check OpgraphFlocqAst.v matches live opgraph ExprDag mirrors
make check-bridge-map    # Verify 60/60 theorem bijection and local artifact links
make layer2              # Unit tests, clippy -D warnings, 68 Creusot replays, and 7 Kani harnesses
make opgraph             # C++20 (-ffp-contract=off) <-> Rust ExprDag & 7/7 mutation suite
make rocq-clean          # Remove rocq/_build/ and any stray compiled artifacts
```

**Axiom audit:** `make check-assumptions` reports **0 custom axioms** across all 60 headline theorems (`9` closed, `45` stdlib-classical, `6` stdlib-classical + kernel primitives) and fails closed on unapproved ones. Standard Rocq stdlib classical-reals axioms (including `ClassicalDedekindReals` and `FunctionalExtensionality`) remain in the TCB; Interval-based results in `L1_6` also use explicitly allowlisted coq-interval kernel primitives (`PrimFloat.*`, `PrimInt63.*`, and `PrimArray.*`).

## Known TCB

The main residual trust is the Rocq kernel and the axioms above; `rustc`/LLVM, Creusot/Why3 provers, and CBMC bounds; exactly `10` `#[trusted]` SIMD FP methods in `layer2_rust/simd_lane/` and `16` `unsafe {` intrinsic blocks in `layer2_rust/simd_arch/` (both locked by `make check-trusted`); the unverified `export_opgraph_flocq` Rust AST emitter (SHA-256 freshness gated); and Layer 3's concrete-input host emulation, NVRTC/PTXAS, CUDA driver, and GPU hardware. No static GPU data-race-freedom proof is claimed. See [`doc/TCB-BOUNDARIES.md`](doc/TCB-BOUNDARIES.md) for the complete matrix.

---

## Documentation & Layout

For the full repository directory tree, local verification flow, and isolation boundaries, see [`doc/OVERVIEW.md`](doc/OVERVIEW.md).

- [`doc/PROBLEM.md`](doc/PROBLEM.md) — bounded benchmark problem specification
- [`doc/ARCHITECTURE-GUIDE.md`](doc/ARCHITECTURE-GUIDE.md) — visual Mermaid guide to the verification stack and CI
- [`doc/PROOF-LAYERS.md`](doc/PROOF-LAYERS.md) — mathematical obligations, formal hypotheses, and proof techniques
- [`doc/BRIDGE-MAP.md`](doc/BRIDGE-MAP.md) — CI-checked `60/60` theorem-to-artifact traceability bijection (not semantic refinement)
- [`doc/TCB-BOUNDARIES.md`](doc/TCB-BOUNDARIES.md) — Trusted Computing Base matrix, non-goals, and caveats
- [`doc/TESTING-AND-PROMOTION.md`](doc/TESTING-AND-PROMOTION.md) — six verification gates and current audit status

## License

MIT License ([`LICENSE`](LICENSE)).

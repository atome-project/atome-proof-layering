# Benchmark Problem Specification

This repository demonstrates a three-layer formal verification methodology on a small, bounded scientific-computing kernel suite. The problem is drawn from the core numerical building blocks of a coupled multiphysics solver, stripped down to self-contained algorithms and standalone source files so each obligation can be read, audited, and replayed without domain-specific background or external dependencies.

---

## 1. Why Three Layers?

A coupled numerical solver combines three distinct classes of correctness obligations that no single verifier handles well alone:

1. **Real and IEEE-754 error analysis** — truncation errors, rounding error accumulation under IEEE-754 `binary64`/`binary32` arithmetic, integer non-overflow, and algebraic optimality of projections and smoothers. Handled in **Rocq** with **Flocq** and **Interval** (Layer 1).
2. **Systems-level control, memory safety, and vectorization** — finite-state termination, mode-safe storage without empty-slice sentinels, overflow-checked indexing, borrow lifetimes, and lane-width-independent SIMD loop equivalence. Handled in **Creusot / Why3** and **Kani** (Layer 2).
3. **Host-to-device structural correspondence** — proving that compiled CUDA C++20 kernel code performs the exact same non-reassociated floating-point operations and takes the same branch decisions as its host-side reference mirror, including across arbitrary thread-block completion orders. Handled by symbolic **`ExprDag` + branch-trace equivalence** (Layer 3).

---

## 2. Layer 1 Mathematical Algorithms (`rocq/theories/`)

All seven problems below are mechanized over $\mathbb{R}$, $\mathbb{Z}$, and Flocq's `binary64`/`binary32` models:

| Algorithm | Problem Statement | Core Property Proved | Module |
| :--- | :--- | :--- | :--- |
| **INT8-sliced `binary64` matrix multiply (Ozaki scheme)** | Split floating-point matrix entries into $S$ signed `i8` slices ($1 \le S \le 8$), accumulate per-slice products in `i32` (or chunked `mma.sync`) and cross-slice sums in `i64`, then reconstruct the result via `ldexp` and `1/127²` scaling in `binary64`. | Exact non-overflow bounds ($k \le 133\,144$ for `i32`, $G_q = 0$ for `i64`), equivalence of chunked and flat integer summation over $\mathbb{Z}$, exact diagonal-sum identity, truncation error bound, and unconditional `error_N_FLT` rounding across the $S$-diagonal reconstruction loop. | `L1_1_Ozaki.v` |
| **Tensor-Train SVD compression & dyadic quantization** | Approximate a high-order tensor via sequential orthogonal projections (Oseledets `TT-SVD`), quantize tensor cores onto a $b$-bit dyadic grid, and fall back to uncompressed storage if the compressed representation exceeds a `0.85×` size threshold. | Pythagorean error orthogonality, concrete non-vacuity witnesses (`proj_first_k`), sequential unweighted and weighted Eckart–Young tail bounds, Cauchy–Schwarz matrix-vector Frobenius contraction, multilinear quantization error bound, and exact zero-error fallback. | `L1_2_TTQuant.v` |
| **Weighted isotonic projection (Barlow PAV)** | Given $n$ values and positive weights, compute the unique weighted $\ell_2$-best non-decreasing sequence via the Pool-Adjacent-Violators (PAV) algorithm. | Length and range-clamp preservation, monotonicity (`mono_violations = 0`), first-order variational inequality, global weighted $\ell_2$ optimality, cone non-expansiveness, and firm non-expansiveness for all inputs. | `L1_3_PAV.v` |
| **Verified-tail order-statistic screening (Wilks)** | Partition a sample into pilot, verified-tail, and interior subsets; screen tail candidates using a residual bound; and aggregate failure probabilities across multiple independent replicas. | Disjoint partition cover, conditional deterministic exactness of upper/lower/two-sided order statistics over concrete `merged_val`, Bonferroni finite-union risk bound, and a concrete uniform finite `ProbSpace` witness inhabiting the abstract hypotheses. | `L1_4_WilksScreen.v` |
| **`binary32` 2×2 block-Jacobi preconditioning** | Store pre-inverted 2×2 diagonal blocks cast from `binary64` to `binary32` and apply them in `binary64` arithmetic. | Normal-range reciprocal safety ($|d| \in [2^{-126}, 2^{126}]$), `binary64`→`binary32` cast safety, and unconditional `error_N_FLT` relative error bound (the 2×2 determinant inversion itself is outside scope). | `L1_5_F32Precond.v` |
| **Piecewise Chebyshev thermal conductivity `k(T)`** | Approximate the empirical Carbajo (2001) fresh-MOX thermal-conductivity correlation on $T \in [298.15, 3100.0]\,\mathrm{K}$ using 64 uniform panels of degree-9 Chebyshev polynomials (640 dyadic IEEE-754 coefficients), evaluated via Clenshaw recurrence, and translate conductivity error into temperature error $\Delta T$. | Exact Clenshaw↔Chebyshev↔Horner equivalence, unconditional `error_N_FLT` evaluation error ($\le 5500\,u_{64}$, zero `op_ok` hypotheses), 64-panel interval enclosure ($\le 10^{-12}$), degree-9 Lipschitz bound, and end-to-end $\Delta T \le 10^{-8}\,\mathrm{K}$ including input-coordinate rounding $|u_f - u_{\mathrm{map}}| \le 16\,u_{64}$. | `MoxKCoeffs.v`, `L1_6_ChebyshevClosures.v` |
| **Two-pass GPU reductions & SpMV dot products** | Reduce an array across thread blocks where each block computes an intra-block binary-tree partial sum and the last arriving block executes a deterministic sequential ascending pass-2 loop; also compute sparse matrix-vector row dot products with explicit FMA (`__fma_rn`) or unfused arithmetic. | Subnormal-exact `binary64` addition (`--ftz=false`), invariance under any `Permutation` of block arrival order, Higham $\gamma$-bound for the combined tree + sequential reduction (depth $h_{\mathrm{intra}} + \text{len}(\text{blocks})$), and unconditional `error_N_FLT` SpMV bounds. | `L1_7_GpuReductions.v` |

---

## 3. Layer 2 Rust Components (`layer2_rust/`)

| Component | Problem Statement | Core Property Proved | Crate |
| :--- | :--- | :--- | :--- |
| **Iterative host controller, witnesses & float-to-index guards** | Manage an iterative coarse-mesh finite-difference (CMFD) fixed-point loop with full/compact within-group storage, bounded step and renewal budgets, flat `(lane, group)` offsets, shared cross-section borrows, and clamped float-to-bin interval lookups. | Mode-safe `WithinGroupStorage`, terminating `CmfdController` (`#[variant]`), overflow-checked `BatchedLaneLayout`, lifetime-bound `SharedXsLease`, strict `mod witness` `ValidatedGrid`, zero-`#[trusted]` `FloatLookupOps` / `lookup_interval_clamped`, and 4 Kani harnesses. | `layer2_rust/host_audit/` |
| **Lane-width-independent SIMD kernels & hardware leaves** | Implement four numerical kernels (`axpy`, Horner `fma_poly`, 2-row `envelope_accum_step`, and `select_clamp`) generically over a 9-operation `Lane` trait instantiated for scalar (`W = 1`), portable 4-wide (`W = 4`), and hardware intrinsics (`Neon2Lane` `W = 2`, `Avx2Lane` `W = 4`). | Universal elementwise equivalence across every slice length $n$ via opaque uninterpreted FP logic functions, verified `load`/`store` bounds, 3 Kani harnesses (`axpy`, `fma_poly`, `envelope_accum_step`), and silicon `f64::to_bits()` tests. TCB locked to `10` `#[trusted]` FP methods (`simd_lane`) and `16` `unsafe {` blocks (`simd_arch`). | `layer2_rust/simd_lane/`, `layer2_rust/simd_arch/` |

---

## 4. Layer 3 CUDA C++20 Kernels (`opgraph/`)

| Kernel | Problem Statement | Core Property Checked | File |
| :--- | :--- | :--- | :--- |
| **CRAM-16 batched complex solver** | Solve a batched 16-pole Chebyshev Rational Approximation Method (CRAM) complex linear system via incomplete partial-fraction (IPF) Gaussian elimination with partial pivoting, zero-skip guards, Smith complex division, and negative clamping. | Exact non-reassociating symbolic `ExprDag` equality and concrete branch-decision trace parity between the local CUDA C++20 kernel and its Rust mirror, including a dedicated fixture exercising all comparison branches (`<T/<F/=T/=F/>T/>F/GT/GF`). | `opgraph/cpp/kernels/cram16_batched.cu` |
| **CMFD resident scaling, fission, and dot3** | Apply cell-wise scaling/fission updates and compute a two-pass 3-vector dot product (`coarse_dot3_last_block`) where the final arriving CTA performs a deterministic ascending reduction over block partials. | Exact canonical DAG equality for all scaling/fission outputs, invariance across 40 permuted CTA arrival schedules (`24` $S_4$ + `16` `grid=6`), and rejection of 7 negative mutations (3 toy, 3 live `.cu` mirror mutations, and 1 branch-trace divergence). | `opgraph/cpp/kernels/cmfd_resident.cu` |

---

## 5. Problem-to-Artifact Summary

| Benchmark Problem | Layer | Proof / Check Artifacts |
| :--- | :--- | :--- |
| Ozaki INT8 GEMM, TT-SVD, PAV, Wilks, `f32` Jacobi, Chebyshev `k(T)`, GPU reductions & SpMV | Layer 1 (Rocq) | [`doc/PROOF-LAYERS.md`](PROOF-LAYERS.md), [`doc/BRIDGE-MAP.md`](BRIDGE-MAP.md) |
| Host controller typestate, storage/layout safety, SIMD `Lane` congruence | Layer 2 (Creusot + Kani) | [`layer2_rust/README.md`](../layer2_rust/README.md), [`doc/PROOF-LAYERS.md`](PROOF-LAYERS.md) |
| CRAM-16 complex solver & CMFD scaling/fission/dot3 kernels | Layer 3 (`ExprDag`) | [`opgraph/README.md`](../opgraph/README.md), [`opgraph/NVRTC_FLAGS.md`](../opgraph/NVRTC_FLAGS.md) |
| Trust boundaries, axioms, and caveats across all problems | Cross-layer | [`doc/TCB-BOUNDARIES.md`](TCB-BOUNDARIES.md), [`doc/TESTING-AND-PROMOTION.md`](TESTING-AND-PROMOTION.md) |

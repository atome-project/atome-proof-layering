# Threat Model & Trusted Computing Base (`TCB`)

This document defines the assurance boundaries, residual trust assumptions, explicit non-goals, and mandatory mathematical caveats for everything verified inside **`atome-proof-layering`**.

---

## 1. Trusted Computing Base Matrix

| Component | Verification Mechanism | Assured Property | Residual TCB (Unproved) |
| :--- | :--- | :--- | :--- |
| **Layer 1 (`rocq/theories/`)** | `Rocq 9.3.1` + `Flocq 4.2.2` + `Interval 4.11.5` (`8` files, **`207 Qed.`**, **`54/54`** headline theorems audited) | Machine-checked unconditional `error_N_FLT` rounding (`L1_1`/`L1_5`/`L1_6`/`L1_7`), Ozaki `i32`/`i64` & `z_diag_acc` reconstruction, TT+dyadic projectors (+ concrete `proj_first_k` witnesses), Barlow `PAV` `L2`-optimality & firm non-expansiveness, conditional Wilks soundness (+ concrete `finite_uniform_prob` witness), `mox_k <= 1e-8 K` incl. `u` error, CTA-perm invariance & sequential pass-2 reductions | Rocq kernel, `rocq-stdlib` classical-reals axioms (`ClassicalDedekindReals`, `Classical_Prop`, `FunctionalExtensionality`), built-in kernel primitives (`PrimFloat`/`FloatAxioms`, `PrimInt63`/`Uint63Axioms`/`Sint63Axioms`, `PrimArray`) on `coq-interval` theorems in `L1_6`, and specification fidelity between `.v` statements and Rust/CUDA code |
| **Coefficient & Bridge Seam** | `scripts/export_mox_k/` (`--check`) + `doc/BRIDGE-MAP.md` (`scripts/check_bridge_map.sh`) | Bit-exact IEEE-754 `(m, e)` coefficient transfer & machine-checked `54/54` theorem-to-artifact bijection; `export_mox_k` acts as an **untrusted certificate generator** because `L1_6_ChebyshevClosures.v` independently proves all `640` exported values satisfy `<= 1e-12` vs `mox_k_analytic` | **Semi-automated** `Real`-to-`f64` seam (not automated refinement from Rocq to Rust/CUDA) |
| **Layer 2 (`layer2_rust/host_audit/`)** | `Creusot 0.16` (**`24`** proof files) + **`3`** `Kani` harnesses + **`5/5`** tests + `unsafe_code = "forbid"` + `#![deny(clippy::indexing_slicing)]` | Mode-safe `WithinGroupStorage`, budget-preserving strict-progress `CmfdController` with verified `drive_to_termination`, overflow-checked `BatchedLaneLayout`, lifetime-bound `SharedXsLease` | `rustc`/LLVM, `creusot-std`, Why3, Alt-Ergo/Z3/CVC5, CBMC bounds |
| **Layer 2 (`layer2_rust/simd_lane/`)** | `Creusot 0.16` (**`34`** proof files) opaque `#[logic(opaque)]` FP model + executable `axpy_simd_eq_scalar` + **`1`** `Kani` harness (`alpha = 1.5_f64`) + **`2/2`** silicon `to_bits()` tests | Lane-for-lane scalar↔SIMD equivalence across all `n` (`0`, `< W`, `k*W`, `k*W+r`); `load`/`store` proved directly in Creusot | TCB confined to **2 leaf implementations** (`ScalarLane`, `Simd4Lane`), comprising **`10` `#[trusted]` FP-arithmetic method impls** (5 per leaf: `add`, `sub`, `mul`, `fma`, `clamp_low`) — **count locked `== 10` in `scripts/check_rust_style.sh`** |
| **Layer 3 (`opgraph/`)** | C++20 `-ffp-contract=off -Wall -Wextra -Werror` symbolic `ExprDag` + **branch-decision trace parity** vs Rust mirrors (`12` ops) | Exact structural DAG equivalence (no reassociation) and exact concrete comparison branch-trace parity on local `cram16_batched.cu` & `cmfd_resident.cu`, incl. full-branch `cram16_branches` fixture (`<T/<F/=T/=F/>T/>F/GT/GF`), `40` permuted CTA arrival schedules, and **`7/7` negative mutations/divergence caught** | NVRTC, PTXAS, CUDA driver, GPU hardware, inline PTX (`mma.sync`), concrete-input branch paths only (not universally quantified over all inputs) |
| **Provenance Check** | SHA-256 verification on `MoxKCoeffs.v` (`--check` in CI) | Byte integrity of `MoxKCoeffs.v` between generator and Rocq proof (values independently checked by `L1_6`) | OS filesystem, SHA-256 collision resistance |

---

## 2. Explicit Non-Goals

1. **No static GPU data-race-freedom proof:** Static DRF verification of CUDA shared-memory kernels is not mechanized here; Layer 3 checks symbolic expression-graph and arrival-permutation invariance on host emulation only.
2. **No monolithic PDE/ODE convergence proof:** Mesh refinement convergence, global nonlinear solver stability, and discretization accuracy are outside proof scope.
3. **No verified GPU compiler or hardware proof:** NVRTC, PTXAS, CUDA drivers, and GPU silicon remain inside the TCB.
4. **No regulatory certification claim:** Formal verification here strengthens mathematical and software assurance but does not replace regulatory qualification standards (e.g., ASME NQA-1 / ISO 19443).

---

## 3. Mandatory Mathematical & Statistical Caveats

Any proof summary, report, or paper excerpt citing these results must preserve the following qualifiers:

- **Ozaki precision factor & dynamic-range caveat (`L1_1_Ozaki.v`):** `ozaki_dot_triangular_bound_R` proves the exact bound `k * 2^(ea+eb) * 2^(-7S) * (64/127) * (S+1)` (not raw `2^(-(7S-1))`), relative to per-row scale exponents $e_{a,r}, e_{b,c}$. Rows mixing extreme magnitudes lose mantissa bits on tiny entries unless further split or equilibrated; `1 / 127^2` contributes up to `0.5 ulp` during `ldexp` reconstruction, and `ozaki_ldexp_reconstruction_bound` applies unconditional `error_N_FLT` rounding across the `S`-diagonal `binary64` loop.
- **Probabilistic tail-screening caveat (`L1_4_WilksScreen.v`):** The `±3·LOO` closure is probabilistic (~99.7% per point under Gaussian residuals), *not* an unconditional deterministic exactness proof. Deterministic exactness holds over concrete `merged_val` only under a certified residual bound, and `wilks_conformal_union_bound_risk` performs Bonferroni finite-union aggregation given per-replica risk `<= alpha_per_rep`.
- **`binary32` Jacobi preconditioner scope (`L1_5_F32Precond.v`):** `block2x2_diag_precond_f32_rel_err` proves unconditional `error_N_FLT` rounding for pre-inverted 2×2 entries cast `f64 -> f32` and applied in `f64`; the 2×2 determinant inversion itself is not modeled.
- **Chebyshev `k(T)` scope (`L1_6_ChebyshevClosures.v`):** `chebyshev_mox_k_end_to_end_within_1e8K` and `chebyshev_mox_k_end_to_end_with_u_err_within_1e8K` hold unconditionally via `error_N_FLT` (zero `op_ok` hypotheses) on **nominal fresh MOX (`x=0.02, p=0.05, bu=0`)** using a **first-order `delta_T` sensitivity proxy** (the second theorem also bounds `|u_f - u_map| <= 16 * u64`).
- **Sequential pass-2 GPU reduction model (`L1_7_GpuReductions.v`):** `two_pass_block_seq_sum_error_bound` matches the sequential ascending loop over block partials in `opgraph/cpp/kernels/cmfd_resident.cu` with depth `h_intra + length blocks` (not a binary tree), and `spmv_row_fma_depth_d_bound` / `spmv_row_nofmad_depth_d1_bound` hold unconditionally via `error_N_FLT`.
- **Inline PTX (`mma.sync.m16n8k32`):** Because C++20 `ExprDag` cannot execute raw hardware PTX directly, `mma.sync` tile summation relies on integer equivalence over `Z` (`ozaki_mma_sync_eq_dp4a_integer_sum`) vs flat `dp4a` and external GPU execution checks.

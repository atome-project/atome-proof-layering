# Formal Proof Layers — `atome-proof-layering`

This document states the exact mathematical obligations, proof techniques, formal hypotheses, and verification commands implemented inside **`atome-proof-layering`**. For the problem statements themselves, see [`PROBLEM.md`](PROBLEM.md); for the `60/60` theorem-to-artifact bijection, see [`BRIDGE-MAP.md`](BRIDGE-MAP.md).

---

## Verification Summary

| Component | Verified Count | Command |
| :--- | :--- | :--- |
| Layer 1 `Rocq` modules (`rocq/theories/`) | `9` files, **`214 Qed.`**, `0 Admitted`, **`60/60`** headline theorems audited | `make rocq && make check-axioms-strict && make check-assumptions` |
| Coefficient certificate generator (`scripts/export_mox_k/`) | `64 × 10 = 640` IEEE-754 dyadic pairs (DCT-II + streaming `CompareWriter` SHA-256 guard) | `make export-mox-k-check` |
| Mechanical `ExprDag` → Flocq AST emitter (`opgraph/src/bin/export_opgraph_flocq.rs`) | `4` live `ExprDag` ASTs (`F2R` dyadic constants, `eval_real`, `eval_rnd`, `eval_b64`, SHA-256 drift gate) | `make export-opgraph-flocq-check` |
| Layer 2 host controller, witness & lookup (`layer2_rust/host_audit/`) | **`34`** Creusot proof files, **`4`** Kani harnesses, **`6/6`** unit + **`6/6`** doc-tests (`0` `unsafe`, `0` `#[trusted]`) | `make layer2` |
| Layer 2 SIMD congruence (`layer2_rust/simd_lane/`) | **`34`** Creusot proof files (**`68`** combined), `0` `unsafe`, `2` leaf impls (**`10`** `#[trusted]` FP methods), **`3`** Kani harnesses, **`2/2`** unit + **`4/4`** doc-tests | `make layer2` |
| Layer 2 hardware SIMD leaves (`layer2_rust/simd_arch/`) | `Neon2Lane` (`aarch64`) + `Avx2Lane` (`x86_64` `avx2+fma`), **`16`** locked `unsafe {` blocks, `0` `#[trusted]`, **`1/1`** silicon unit test | `make layer2 && make check-trusted` |
| Layer 3 symbolic `ExprDag` (`opgraph/`) | **`5`** lib + **`1`** bin unit + **`6`** integration + **`6`** doc-tests, `16 B` packed `Node`/`Key`, `12` ops, branch traces, `40` CTA perms, **`7/7`** mutations caught | `make opgraph` |
| Formatting, rustdoc & TCB locks | `rustfmt`, `clang-format`, SPDX, 90/79/80-col banners, `32 UNSAFE` banners / `16` `unsafe {`, `#[trusted] == 10`, `0` rustdoc warnings | `make fmt-check && make check-trusted && make doc-check` |
| Theorem-to-code bridge map (`doc/BRIDGE-MAP.md`) | **`60/60`** exact bijection + local identifier checks | `make check-bridge-map` |
| `opam` switch lock (`rocq/atome-rocq.opam.switch`) | **`10/10`** pinned packages verified | `make check-rocq-switch` |

---

## Layer 1 — Foundational Real & IEEE-754 Arithmetic (`rocq/theories/`)

Verified using **The Rocq Prover 9.3.1**, **rocq-stdlib 9.2.0**, **coq-flocq 4.2.2**, and **coq-interval 4.11.5** inside the isolated `atome-rocq` `opam` switch.

`make check-assumptions` runs `Print Assumptions` on all **60** headline theorems and fails closed unless every axiom belongs to the approved standard-library classical-reals set (`ClassicalDedekindReals`, `Classical_Prop`, `FunctionalExtensionality`, `ProofIrrelevance`) or kernel machine primitives used by `coq-interval` reflection in `L1_6`:

- **`9`** theorems closed under the global context (no axioms)
- **`45`** theorems using only stdlib classical-reals axioms
- **`6`** theorems in `L1_6_ChebyshevClosures.v` using stdlib classical-reals axioms plus `coq-interval` kernel primitives

| Module | `Qed.` | Proof Technique, Obligations & Key Hypotheses |
| :--- | ---: | :--- |
| [`rocq/theories/L1_1_Ozaki.v`](../rocq/theories/L1_1_Ozaki.v) | `40` | Exact integer non-overflow (`k <= 133,144` in `i32`, `G_q = 0` in `i64`), chunked `mma.sync` vs flat `__dp4a` equivalence over `Z`, exact `z_diag_acc` identity (`ozaki_diag_acc_eq_triang_dot`), sharp factor `k * 2^(ea+eb) * 2^(-7S) * (64/127) * (S+1)`, `1/127^2` `<= 0.5 ulp`, and unconditional `error_N_FLT` end-to-end `S`-diagonal `binary64` loop (`ozaki_ldexp_reconstruction_bound`). **Hypothesis:** bounded intra-row dynamic range relative to `e_{a,r}`. |
| [`rocq/theories/L1_2_TTQuant.v`](../rocq/theories/L1_2_TTQuant.v) | `34` | Explicit orthogonal-projector Pythagorean lemma (`orth_projector_error_orthogonal`), **concrete non-vacuity witnesses** `proj_first_k_is_orth_projector` and `proj_first_k_is_w_orth_projector`, unweighted and weighted `TT-SVD` Eckart–Young tail bounds, Cauchy–Schwarz `mat_vec_normF_le`, multilinear `dyadic_quant_vec_bound` wired into `tt_dyadic_core_quantization_bound`, and exact `17/20 = 0.85x` fallback. |
| [`rocq/theories/L1_3_PAV.v`](../rocq/theories/L1_3_PAV.v) | `47` | Barlow `PAV` length/cone/range preservation (`mono_violations = 0`), first-order variational inequality, exact weighted `L2` optimality (`pav_l2_optimal`), cone non-expansiveness, and firm non-expansiveness (`pav_firmly_nonexpansive`) for all inputs `x1, x2`. |
| [`rocq/theories/L1_4_WilksScreen.v`](../rocq/theories/L1_4_WilksScreen.v) | `26` | Disjoint `pilot`/`verified`/`interior` partition, concrete `merged_val` definition, conditional verified-tail Wilks soundness under a certified deterministic residual bound, Bonferroni finite-union risk aggregation (`wilks_conformal_union_bound_risk`), and **concrete non-vacuity witness** `finite_uniform_prob` (`ProbSpace` over `{0, ..., n - 1}`) + `finite_uniform_prob_bonferroni`. **Caveat:** `±3·LOO` is probabilistic, not unconditional. |
| [`rocq/theories/L1_5_F32Precond.v`](../rocq/theories/L1_5_F32Precond.v) | `10` | Normal-range `binary32` reciprocal safety (`|diag| in [2^-126, 2^126]`), `f64 -> f32` cast safety, and unconditional `error_N_FLT` relative error bound (`+ 3 * (1 + u64) * eta64`) on pre-inverted 2×2 diagonal entries applied in `f64` (2×2 determinant inversion not modeled). |
| [`rocq/theories/MoxKCoeffs.v`](../rocq/theories/MoxKCoeffs.v) | `2` | Exact `64 × 10 = 640` IEEE-754 `(m, e)` pairs exported by the untrusted certificate generator `scripts/export_mox_k/` (SHA-256 `94b84e4abc106977a4911002f64a814d0a835364672574eefd29411013214958`) and independently checked inside `L1_6_ChebyshevClosures.v`. |
| [`rocq/theories/L1_6_ChebyshevClosures.v`](../rocq/theories/L1_6_ChebyshevClosures.v) | `30` | Degree-9 × 64-panel Chebyshev `k(T)` `binary64` forward error via unconditional `error_N_FLT` (**zero `op_ok` hypotheses**; `<= 5500 * u64`), `coq-interval` 64-panel enclosure, degree-9 Lipschitz bound (`cheb_T_lipschitz_deg9`), and end-to-end `delta_T <= 1e-8 K` including `|u_f - u_map| <= 16 * u64` (nominal fresh MOX `x=0.02, p=0.05, bu=0`, first-order sensitivity proxy). |
| [`rocq/theories/L1_7_GpuReductions.v`](../rocq/theories/L1_7_GpuReductions.v) | `18` | Subnormal-exact `binary64` addition (`--ftz=false`), `scatter_blocks` + sequential pass-2 model matching `opgraph/cpp/kernels/cmfd_resident.cu` (`two_pass_reduction_cta_perm_independent` for arbitrary `Permutation`, `two_pass_block_seq_sum_error_bound` with depth `h_intra + length blocks`), and unconditional `error_N_FLT` SpMV FMA / non-FMA bounds. |
| [`rocq/theories/OpgraphFlocqAst.v`](../rocq/theories/OpgraphFlocqAst.v) | `7` | Generated by `opgraph/src/bin/export_opgraph_flocq.rs` (`make export-opgraph-flocq-check`, SHA-256 `bdfff57e98e24f0d66e1a39ce379e07b68549819b819d7e7adca4ee20cb42a3a`): `4` live `ExprDag` ASTs with explicit `F2R (Float radix2 m k)` constants, `eval_real`, `eval_rnd` (`round radix2 (FLT_exp (-1074) 53) ZnearestE` keeping `EFma` distinct from `EAdd (EMul ...)`), and `eval_b64`. |

---

## Layer 2 — Deductive Rust Verification & Bounded Checking (`layer2_rust/`)

Verified with **Creusot 0.16 / Why3** (Alt-Ergo, Z3, CVC5) and **Kani 0.68.0** (CBMC) on `nightly-2026-10-26`, totaling **`68` proved Creusot files**, **`7/7` Kani harnesses**, and **`9/9` unit tests**:

1. **Host controller typestate, witness encapsulation & float-to-index safety ([`layer2_rust/host_audit/README.md`](../layer2_rust/host_audit/README.md)):**
   - `34` Creusot proof files, `4` Kani harnesses, `6/6` unit + `6/6` doc-tests, `unsafe_code = "forbid"`, `#![deny(clippy::indexing_slicing)]`, zero `#[trusted]`.
   - Verifies `WithinGroupStorage`, `CmfdController` (`drive_to_termination` with decreasing `#[variant]`), overflow-checked `BatchedLaneLayout`, lifetime-bound `SharedXsLease`, strict `mod witness` `ValidatedGrid` (private `grid` field inaccessible to sibling functions), and zero-`#[trusted]` `FloatLookupOps` + `lookup_interval_clamped` / `fetch_interval_clamped` + ZST `#[inline(always)]` `NativeFloatLookup`.
   - Kani covers `check_cmfd_cycle_terminates`, `check_batched_lane_offset_bounds`, `check_within_group_storage_no_panic`, and `check_validated_grid_lookup_f64`.
2. **Opaque-FP universal SIMD congruence ([`layer2_rust/simd_lane/README.md`](../layer2_rust/simd_lane/README.md)):**
   - `34` Creusot proof files, `3` Kani harnesses (`axpy`, `fma_poly` with `kani::assume(c.is_finite())`, `envelope_accum_step`), `2/2` silicon `to_bits()` tests across 15 slice lengths.
   - Models floating-point primitives (`fp_add`, `fp_sub`, `fp_mul`, `fp_fma`, `fp_select`, `fp_gt`) as **opaque uninterpreted `#[logic(opaque)]` functions**, enabling provers to establish exact algebraic congruence across all slice lengths `n` (`0`, `< W`, `k*W`, `k*W+r`) without SMT bitvector blowup.
   - All 4 `load`/`store` methods are proved directly in Creusot. Only the **`2` leaf implementations** (`ScalarLane`, `Simd4Lane`) carry `#[trusted]` annotations — **`10` FP-arithmetic methods total** (5 per leaf), locked by `make check-trusted`.
   - Executable Creusot-verified `axpy_simd_eq_scalar` invokes both implementations on shared inputs and proves elementwise equality.
3. **Isolated hardware SIMD leaves ([`layer2_rust/simd_arch/README.md`](../layer2_rust/simd_arch/README.md)):**
   - `Neon2Lane` (`aarch64`, accumulator-first `vfmaq_f64(add_rhs, self, mul_rhs)`) and `Avx2Lane` (`x86_64`, compile-time `target_feature = "avx2", target_feature = "fma"` gate).
   - Excluded from Creusot (`default-members`); **`16` locked `unsafe {` blocks**, **`0` `#[trusted]`**, verified on silicon via bit-exact `f64::to_bits()` differential tests across 15 lengths.

---

## Layer 3 — Symbolic `ExprDag` & Branch-Trace Equivalence (`opgraph/`)

Compiles the local CUDA C++20 kernels (`opgraph/cpp/kernels/{cram16_batched,cmfd_resident}.cu`) with `double` replaced by a non-reassociating symbolic scalar `opgraph::Real64` (`-std=c++20 -O2 -ffp-contract=off -Wall -Wextra -Werror`), comparing canonical topological DAG serializations and concrete comparison branch traces against pure Rust mirrors ([`opgraph/README.md`](../opgraph/README.md)):

- `16 B` packed `Node`/`Key` layout (`3 × u32` + 1-byte `Op`) with `const_bits` and `input_labels` side tables and `O(|DAG|)` post-order canonicalization (`sexpr` / `sexpr_into`).
- `12` `Op` variants, compound assignments (`+=`, `-=`, `*=`, `/=`), and value comparisons match between C++20 and Rust.
- Verifies `cram16_batched.cu` (including a dedicated `cram16_branches` fixture exercising `<T/<F/=T/=F/>T/>F/GT/GF`), `cmfd_resident.cu` scaling/fission, and **`40` permuted CTA arrival schedules** (`24` `S_4` + `16` `grid=6`) via the reusable `CtaPool` worker pool.
- Negative-mutation suite confirms **`7/7` injected faults are caught** (`3` toy DAG faults, `3` live `.cu` mirror faults, and `1` branch-trace divergence).
- **Limitation:** Because comparisons evaluate concrete `.val` fields, equivalence holds along exercised branch paths rather than universally over all inputs. NVRTC strict-flag hardening protocol for live GPUs: [`opgraph/NVRTC_FLAGS.md`](../opgraph/NVRTC_FLAGS.md).

# Machine-Checked Layer 1 ↔ Layer 2 ↔ Layer 3 Bridge Map

Maps **all `60/60` audited Layer 1 Rocq headline theorems** (verified against `scripts/check_rocq_assumptions.sh`, `rocq/theories/*.v`, and local harnesses by `scripts/check_bridge_map.sh`) to their corresponding domain model, Layer 2/3 artifacts inside this repository, shared hypotheses, and residual caveats.

> **Semantic seam status:** Semi-automated (bit-exact `scripts/export_mox_k` coefficient certificate + mechanical `opgraph` Flocq AST emitter with `--check` SHA-256 freshness gate + `doc/BRIDGE-MAP.md` bijection check in CI + bounded `Kani` `f64` harnesses + `opgraph` symbolic DAG equivalence). Automated `Real`-to-`f64` refinement from Rocq to Rust/CUDA is out of scope.

---

## 1. Complete 60-Theorem Layer 1 → Domain → Layer 2 / Layer 3 Map

| Layer 1 Rocq Theorem | Module | Modeled Numerical Domain | Local Check / Artifact | Key Hypothesis / Caveat |
| :--- | :--- | :--- | :--- | :--- |
| `OzakiZ.ozaki_guard_bits_ge_b_plus_2` | `rocq/theories/L1_1_Ozaki.v` | Ozaki multi-slice INT8 GEMM | `scripts/check_rocq_assumptions.sh` | `1 <= S <= 8`, `b_eff = 7S - 1`, `q >= b_eff + 2` |
| `OzakiZ.ozaki_i32_slice_no_overflow` | `rocq/theories/L1_1_Ozaki.v` | Ozaki multi-slice INT8 GEMM | `scripts/check_rocq_assumptions.sh` | Single-slice `i32`: `k * 127^2 <= 2^31 - 1` |
| `OzakiZ.ozaki_i32_max_k_sharp` | `rocq/theories/L1_1_Ozaki.v` | Ozaki multi-slice INT8 GEMM | `scripts/check_rocq_assumptions.sh` | Sharp bound `k <= 133,144` |
| `OzakiZ.ozaki_i64_cross_slice_wraparound_free` | `rocq/theories/L1_1_Ozaki.v` | Ozaki multi-slice INT8 GEMM | `scripts/check_rocq_assumptions.sh` | Cross-slice `i64`: `S * k * 127^2 < 2^62` (`G_q = 0`) |
| `OzakiZ.ozaki_mma_sync_eq_dp4a_integer_sum` | `rocq/theories/L1_1_Ozaki.v` | Tiled `mma.sync` vs flat `dp4a` | `opgraph/NVRTC_FLAGS.md` | Chunked tile summation equals flat `dp4a` over `Z` |
| `OzakiFP64.ozaki_splitting_invariant_R` | `rocq/theories/L1_1_Ozaki.v` | Ozaki scalar splitting recurrence | `scripts/check_rocq_assumptions.sh` | Bounded intra-row dynamic range vs `e_{a,r}` |
| `OzakiFP64.ozaki_triangular_truncation_bound_R` | `rocq/theories/L1_1_Ozaki.v` | Ozaki triangular pruning | `scripts/check_rocq_assumptions.sh` | Triangular pruning `s_a + s_b < S` |
| `OzakiFP64.ozaki_dot_triangular_bound_R` | `rocq/theories/L1_1_Ozaki.v` | Ozaki dot-product truncation | `scripts/check_rocq_assumptions.sh` | Exact factor `k * 2^(ea+eb) * 2^(-7S) * (64/127) * (S+1)` (bounded intra-row dynamic range vs `e_{a,r}`, not raw `2^(-(7S-1))`) |
| `OzakiFP64.ozaki_diag_acc_eq_triang_dot` | `rocq/theories/L1_1_Ozaki.v` | Ozaki diagonal accumulation | `scripts/check_rocq_assumptions.sh` | Exact identity equating diagonal-summed `OzakiZ.z_diag_acc` to `ozaki_triang_dot_R` |
| `OzakiFP64.ozaki_inv_127_sq_f64_err` | `rocq/theories/L1_1_Ozaki.v` | Ozaki `1/127^2` scaling constant | `scripts/check_rocq_assumptions.sh` | `1/127^2` incurs `<= 0.5 ulp` in `binary64` |
| `OzakiFP64.ozaki_ldexp_exact_normal` | `rocq/theories/L1_1_Ozaki.v` | Ozaki `ldexp` power-of-two scaling | `opgraph/NVRTC_FLAGS.md` | Power-of-two scaling exact in normal range |
| `OzakiFP64.ozaki_ldexp_reconstruction_bound` | `rocq/theories/L1_1_Ozaki.v` | End-to-end `S`-diagonal `binary64` loop | `scripts/check_rocq_assumptions.sh` | Unconditional `error_N_FLT` rounding; intra-row dynamic-range caveat applies |
| `orth_projector_error_orthogonal` | `rocq/theories/L1_2_TTQuant.v` | Orthogonal-projector geometry | `scripts/check_rocq_assumptions.sh` | Pythagorean orthogonality `(I - P) T ⊥ (P T - T_hat)` when `P T_hat = T_hat` |
| `proj_first_k_is_orth_projector` | `rocq/theories/L1_2_TTQuant.v` | Coordinate-truncation projector | `scripts/check_rocq_assumptions.sh` | Concrete non-vacuity witness inhabiting `is_orth_projector` for `k <= n` |
| `proj_first_k_is_w_orth_projector` | `rocq/theories/L1_2_TTQuant.v` | Weighted coordinate-truncation projector | `scripts/check_rocq_assumptions.sh` | Concrete non-vacuity witness inhabiting `is_w_orth_projector` for any `W` (`length W = n`, `k <= n`) |
| `tt_svd_eckart_young_tail` | `rocq/theories/L1_2_TTQuant.v` | Oseledets (2011) `TT-SVD` tail | `scripts/check_rocq_assumptions.sh` | Sequential orthogonal-projector truncation bound |
| `tt_svd_weighted_eckart_young_tail` | `rocq/theories/L1_2_TTQuant.v` | Weighted `TT-SVD` tail | `scripts/check_rocq_assumptions.sh` | Weighted Frobenius norm truncation |
| `mat_vec_normF_le` | `rocq/theories/L1_2_TTQuant.v` | Matrix-vector Frobenius contraction | `scripts/check_rocq_assumptions.sh` | Submultiplicativity via Cauchy–Schwarz + orthonormal core |
| `tt_dyadic_core_quantization_bound` | `rocq/theories/L1_2_TTQuant.v` | `b`-bit dyadic core quantization | `scripts/check_rocq_assumptions.sh` | Wired `dyadic_quant_vec_bound` multilinear telescoping |
| `anti_bloat_fallback_exact` | `rocq/theories/L1_2_TTQuant.v` | Codec anti-bloat fallback | `scripts/check_rocq_assumptions.sh` | Exact `17/20 = 0.85x` fallback gives error `0` |
| `pav_length` | `rocq/theories/L1_3_PAV.v` | Barlow (1972) isotonic `PAV` | `scripts/check_rocq_assumptions.sh` | Block-count conservation `sum cnts == n` |
| `pav_in_monotone_cone` | `rocq/theories/L1_3_PAV.v` | Barlow (1972) isotonic `PAV` | `scripts/check_rocq_assumptions.sh` | `mono_violations = 0` on output |
| `pav_preserves_range_clamp` | `rocq/theories/L1_3_PAV.v` | Barlow (1972) isotonic `PAV` | `scripts/check_rocq_assumptions.sh` | Output lies inside `[min_orig, max_orig]` |
| `pav_variational_inequality` | `rocq/theories/L1_3_PAV.v` | Barlow (1972) isotonic `PAV` | `scripts/check_rocq_assumptions.sh` | First-order monotone-cone variational inequality |
| `pav_l2_optimal` | `rocq/theories/L1_3_PAV.v` | Barlow (1972) isotonic `PAV` | `scripts/check_rocq_assumptions.sh` | Exact weighted `L2` optimality `||x - P_C(x)||_w <= ||x - y||_w` for all monotone `y` |
| `pav_cone_nonexpansive` | `rocq/theories/L1_3_PAV.v` | Barlow (1972) isotonic `PAV` | `scripts/check_rocq_assumptions.sh` | `||P_C(x) - y||_w <= ||x - y||_w` for monotone `y` |
| `pav_firmly_nonexpansive` | `rocq/theories/L1_3_PAV.v` | Barlow (1972) isotonic `PAV` | `scripts/check_rocq_assumptions.sh` | Firm non-expansiveness and `||P_C(x1) - P_C(x2)||_w <= ||x1 - x2||_w` for all `x1, x2` |
| `wilks_partition_disjoint_cover` | `rocq/theories/L1_4_WilksScreen.v` | Verified-tail screening partition | `scripts/check_rocq_assumptions.sh` | Disjoint `pilot` / `verified` / `interior` partition |
| `wilks_upper_exact_under_deterministic_residual_bound` | `rocq/theories/L1_4_WilksScreen.v` | Upper-tail order-statistic screening | `scripts/check_rocq_assumptions.sh` | Concrete `merged_val`; conditional on certified deterministic residual bound |
| `wilks_lower_exact_under_deterministic_residual_bound` | `rocq/theories/L1_4_WilksScreen.v` | Lower-tail order-statistic screening | `scripts/check_rocq_assumptions.sh` | Concrete `merged_val`; conditional on certified deterministic residual bound |
| `wilks_two_sided_exact_under_deterministic_residual_bound` | `rocq/theories/L1_4_WilksScreen.v` | Two-sided order-statistic screening | `scripts/check_rocq_assumptions.sh` | Concrete `merged_val`; `±3·LOO` heuristic is probabilistic, not unconditional |
| `wilks_conformal_union_bound_risk` | `rocq/theories/L1_4_WilksScreen.v` | Conformal screening risk budget | `scripts/check_rocq_assumptions.sh` | Bonferroni finite-union risk aggregation given per-replica risk `<= alpha_per_rep` |
| `finite_uniform_prob_bonferroni` | `rocq/theories/L1_4_WilksScreen.v` | Finite uniform `ProbSpace` witness | `scripts/check_rocq_assumptions.sh` | Concrete non-vacuity witness instantiating `wilks_conformal_union_bound_risk` on `{0, ..., n - 1}` (zero new axioms) |
| `binary32_normal_reciprocal_finite_normal` | `rocq/theories/L1_5_F32Precond.v` | `binary32` reciprocal safety | `scripts/check_rocq_assumptions.sh` | `|diag| in [2^-126, 2^126]` required |
| `binary64_to_binary32_normal_safe` | `rocq/theories/L1_5_F32Precond.v` | `binary64 -> binary32` cast safety | `scripts/check_rocq_assumptions.sh` | Cast safety inside normal `binary32` range |
| `block2x2_diag_precond_f32_rel_err` | `rocq/theories/L1_5_F32Precond.v` | 2×2 block-Jacobi preconditioner | `scripts/check_rocq_assumptions.sh` | Pre-inverted 2×2 entries cast `f64 -> f32` and applied in `f64` (unconditional via `error_N_FLT`; 2×2 determinant inversion not modeled) |
| `mox_k_coeffs_panel_count` | `rocq/theories/MoxKCoeffs.v` | Carbajo (2001) MOX table panels | `scripts/export_mox_k/src/main.rs` (`--check`) | `64` uniform panels on `[298.15, 3100.0]` K |
| `mox_k_coeffs_all_len10` | `rocq/theories/MoxKCoeffs.v` | Carbajo (2001) MOX table degree | `scripts/export_mox_k/src/main.rs` (`--check`) | Degree `9` (`10` IEEE-754 dyadic coeffs/panel) |
| `clenshaw_deg9_eq_chebyshev_sum` | `rocq/theories/L1_6_ChebyshevClosures.v` | Degree-9 Clenshaw recurrence | `scripts/export_mox_k/src/main.rs` (`--check`) | Exact real algebraic equivalence |
| `eval_panel_horner_eq_clenshaw` | `rocq/theories/L1_6_ChebyshevClosures.v` | Horner vs Clenshaw panel form | `scripts/export_mox_k/src/main.rs` (`--check`) | Exact algebraic equivalence |
| `chebyshev_mox_k_f64_eval_error` | `rocq/theories/L1_6_ChebyshevClosures.v` | `binary64` Clenshaw forward error | `scripts/export_mox_k/src/main.rs` (`--check`) | Unconditional `error_N_FLT` (zero `op_ok` hyps): `<= 5500*u64` and `<= 1e-12` |
| `mox_k_all_panels_sum_abs_le_10` | `rocq/theories/L1_6_ChebyshevClosures.v` | Exported 64-panel `L1` coeff bound | `scripts/export_mox_k/src/main.rs` (`--check`) | Uses `coq-interval` kernel primitives |
| `mox_k_analytic_lower_bound` | `rocq/theories/L1_6_ChebyshevClosures.v` | Analytic MOX `k(T)` lower bound | `scripts/check_rocq_assumptions.sh` | Uses `coq-interval` kernel primitives |
| `chebyshev_mox_k_approx_error_1e12` | `rocq/theories/L1_6_ChebyshevClosures.v` | 64-panel analytic enclosure | `scripts/export_mox_k/src/main.rs` (`--check`) | Uses `coq-interval` kernel primitives |
| `chebyshev_mox_k_total_within_1e8K` | `rocq/theories/L1_6_ChebyshevClosures.v` | Total approximation + eval gate | `scripts/export_mox_k/src/main.rs` (`--check`) | Uses `coq-interval` kernel primitives |
| `chebyshev_mox_k_end_to_end_within_1e8K` | `rocq/theories/L1_6_ChebyshevClosures.v` | End-to-end MOX `k(T)` `<= 1e-8 K` | `scripts/export_mox_k/src/main.rs` (`--check`) | Unconditional `error_N_FLT` (zero `op_ok` hyps), nominal fresh MOX (`x=0.02, p=0.05, bu=0`), first-order `delta_T` sensitivity proxy |
| `cheb_T_lipschitz_deg9` | `rocq/theories/L1_6_ChebyshevClosures.v` | Degree-9 Chebyshev Lipschitz bound | `scripts/check_rocq_assumptions.sh` | `k^2 * |u1 - u2|` via `MVT_cor2` |
| `chebyshev_mox_k_end_to_end_with_u_err_within_1e8K` | `rocq/theories/L1_6_ChebyshevClosures.v` | End-to-end incl. `u` rounding error | `scripts/export_mox_k/src/main.rs` (`--check`) | Unconditional `error_N_FLT` (zero `op_ok` hyps), nominal fresh MOX (`x=0.02, p=0.05, bu=0`), first-order `delta_T` sensitivity proxy; also includes `|u_f - u_map| <= 16*u64` |
| `b64_plus_rel_error_exact_subnormal` | `rocq/theories/L1_7_GpuReductions.v` | Subnormal-safe `binary64` addition | `opgraph/tests/opgraph_equiv.rs` | Requires `--ftz=false` on device |
| `two_pass_reduction_cta_perm_independent` | `rocq/theories/L1_7_GpuReductions.v` | `opgraph/cpp/kernels/cmfd_resident.cu` | `opgraph_cmfd_dot3_permuted_schedule_matches_blocked_dot3` | Arbitrary `Permutation perm (seq 0 n_blocks)` invariance over `scatter_blocks` + sequential pass-2 |
| `tree_sum_error_bound` | `rocq/theories/L1_7_GpuReductions.v` | Intra-block binary-tree reduction | `opgraph_cmfd_dot3_permuted_schedule_matches_blocked_dot3` | Higham `gamma_h * sum |x_i|` bound |
| `two_pass_block_seq_sum_error_bound` | `rocq/theories/L1_7_GpuReductions.v` | `opgraph/cpp/kernels/cmfd_resident.cu` | `opgraph_cmfd_dot3_permuted_schedule_matches_blocked_dot3` | Sequential ascending pass-2 (depth `h_intra + length blocks`, `--fmad=false`) |
| `spmv_row_fma_depth_d_bound` | `rocq/theories/L1_7_GpuReductions.v` | Fused-FMA SpMV row dot product | `opgraph/NVRTC_FLAGS.md` | Unconditional `error_N_FLT` bound for explicit `__fma_rn` depth-`d` tree (`+ len * (1 + gamma_u) * eta64`) |
| `spmv_row_nofmad_depth_d1_bound` | `rocq/theories/L1_7_GpuReductions.v` | Non-fused SpMV row dot product | `opgraph/NVRTC_FLAGS.md` | Unconditional `error_N_FLT` bound for `--fmad=false` depth-`(d+1)` tree (`+ len * (1 + gamma_u) * eta64`) |
| `opgraph_flocq_ast_count` | `rocq/theories/OpgraphFlocqAst.v` | Emitted `ExprDag` AST count | `opgraph/src/bin/export_opgraph_flocq.rs` | Exactly `4` live `opgraph` mirror ASTs exported with SHA-256 drift gate |
| `opgraph_all_consts_binary64_format` | `rocq/theories/OpgraphFlocqAst.v` | Emitted dyadic `EConst m k` format | `opgraph/src/bin/export_opgraph_flocq.rs` | Every constant is exact `F2R (Float radix2 m k)` in `FLT_exp (-1074) 53` |
| `opgraph_cmfd_scale_copy_real_eq` | `rocq/theories/OpgraphFlocqAst.v` | `cmfd_scale_copy_mirror` exact real semantics | `opgraph/src/bin/export_opgraph_flocq.rs` | `eval_real` equals `alpha * s0` |
| `opgraph_cmfd_fission_y1_eq_neg2_y0` | `rocq/theories/OpgraphFlocqAst.v` | `cmfd_fission_mirror` `y[1]` vs `y[0]` | `opgraph/src/bin/export_opgraph_flocq.rs` | `eval_real` proves exact `y[1] = -2 * y[0]` over `R` |
| `opgraph_cmfd_scale_copy_rnd_format` | `rocq/theories/OpgraphFlocqAst.v` | `cmfd_scale_copy_mirror` `eval_rnd` format | `opgraph/src/bin/export_opgraph_flocq.rs` | `eval_rnd` under `round radix2 (FLT_exp (-1074) 53) ZnearestE` lies in `FLT_exp` |
| `opgraph_fma_horner_rnd_format` | `rocq/theories/OpgraphFlocqAst.v` | Horner `EFma` `eval_rnd` format | `opgraph/src/bin/export_opgraph_flocq.rs` | Single-rounding `EFma` (`rnd64 (a * b + c)`) lies in `FLT_exp (-1074) 53` |

---

## 2. Layer 2 & Layer 3 Targets

| Layer Obligation | File | Proof / Test Mechanism |
| :--- | :--- | :--- |
| **SIMD Lane Congruence** | `layer2_rust/simd_lane/src/lib.rs` | Creusot (`34` files; `2` leaf impls / **`10` `#[trusted]` FP methods**, `load`/`store` proved in Creusot) + executable `axpy_simd_eq_scalar` + `3` Kani harnesses (`check_simd4_matches_scalar_axpy_f64`, `check_simd4_matches_scalar_fma_poly_f64`, `check_simd4_matches_scalar_envelope_accum_f64`) |
| **Hardware SIMD Backends (Isolated `unsafe`)** | `layer2_rust/simd_arch/src/lib.rs` | `Neon2Lane` (`aarch64`, `vfmaq_f64` accumulator-first) + `Avx2Lane` (`x86_64`, compile-time `avx2+fma` gate); **`16` locked `unsafe {` blocks**, **`0` `#[trusted]`**, bit-exact `to_bits()` silicon test across 15 lengths |
| **Host Controller, Witness & Lookup Safety** | `layer2_rust/host_audit/src/lib.rs` | Creusot (`34` files; `drive_to_termination`, `mod witness` `ValidatedGrid`, zero-`#[trusted]` `FloatLookupOps` / `lookup_interval_clamped`) + `4` Kani harnesses (`check_cmfd_cycle_terminates`, `check_batched_lane_offset_bounds`, `check_within_group_storage_no_panic`, `check_validated_grid_lookup_f64`) |
| **Mechanical `ExprDag` → Flocq AST Emitter** | `opgraph/src/bin/export_opgraph_flocq.rs` | Unverified Rust AST emitter with pure-Rust FIPS-180-4 SHA-256 `--check` gate exporting `rocq/theories/OpgraphFlocqAst.v` (`4` ASTs, `F2R` dyadic constants, `eval_real`, `eval_rnd`, `eval_b64`) |
| **Symbolic `ExprDag` & Branch-Trace Equivalence** | `opgraph/tests/opgraph_equiv.rs` | C++20 `-ffp-contract=off -Wall -Wextra -Werror` vs Rust mirrors over local `opgraph/cpp/kernels/` (`cram16`, `cram16_branches` full-branch trace parity, `cmfd_resident`, `40` CTA perms, **`7/7` negative mutations/divergence caught**) |

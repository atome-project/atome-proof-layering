# Opaque-FP SIMD `Lane` Trait Proofs (`atome-simd-lane`)

Verifies lane-for-lane scalar↔SIMD loop equivalence across **every** slice length `n` (`0`, `< W`, `k * W`, and `k * W + r`) by modeling IEEE-754 `binary64` FP arithmetic operations as opaque uninterpreted `#[logic(opaque)]` functions (`fp_add`, `fp_sub`, `fp_mul`, `fp_fma`, `fp_select`, `fp_gt`).

- **Zero `unsafe`** inside `simd_lane` (hardware intrinsics live in isolated sibling crate [`../simd_arch/`](../simd_arch/README.md)).
- **TCB leaf count:** confined to **2 leaf implementations** (`ScalarLane` `W = 1`, `Simd4Lane` `W = 4` aligned 32 bytes), comprising **`10` `#[trusted]` FP-arithmetic method impls** (5 per leaf: `add`, `sub`, `mul`, `fma`, `clamp_low`). All 4 `load`/`store` methods are **proved directly in Creusot** (not `#[trusted]`).
- **Zero-`#[trusted]` generic kernels proved in Creusot:**
  1. `axpy_generic<L: Lane>` (+ executable Creusot-verified wrapper `axpy_simd_eq_scalar` calling both `ScalarLane` and `Simd4Lane` and proving elementwise equality)
  2. `fma_poly_generic<L: Lane>` (Horner polynomial shape)
  3. `envelope_accum_step_generic<L: Lane>` (2-row step)
  4. `select_clamp_generic<L: Lane>` (lane-masked lower clamp)
- **Silicon validation & Kani:** exact `f64::to_bits()` differential tests across `n ∈ {0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 63, 64, 65}` covering normal values, subnormals, `±0.0`, `±Inf`, and `NaN`, plus **`3` Kani harnesses**: `check_simd4_matches_scalar_axpy_f64` (non-unit `alpha = 1.5_f64`), `check_simd4_matches_scalar_fma_poly_f64` (`kani::assume(c.is_finite())` due to CBMC 6.11 `feraiseexcept` assertion on non-finite `fma`), and `check_simd4_matches_scalar_envelope_accum_f64`.
- **Checks:** `2/2` silicon unit tests + `4/4` doc-tests, **`34` Creusot proof files** (`0` unproved goals), **`3` Kani harnesses**.

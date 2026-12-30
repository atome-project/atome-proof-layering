// SPDX-License-Identifier: MIT

//! Isolated hardware SIMD [`atome_simd_lane::Lane`] leaf implementations using `core::arch` intrinsics.
//!
//! Excluded from Creusot deductive proofs (`default-members`) because it wraps platform
//! intrinsics directly with scoped `unsafe` blocks, explicit bounds assertions, and zero
//! `#[trusted]` annotations. Verified on silicon via bit-exact `f64::to_bits()`
//! differential tests against [`atome_simd_lane::ScalarLane`] across all 4 proved
//! generic kernels.
//!
//! # Supported Targets
//!
//! * `aarch64`: `Neon2Lane` (`W = 2`, ARM NEON `float64x2_t`).
//! * `x86_64` with `avx2` + `fma`: `Avx2Lane` (`W = 4`, `__m256d`).

#![allow(
    unsafe_code,
    reason = "isolated hardware SIMD Lane leaf using core::arch NEON/AVX2 intrinsics"
)]
#![deny(clippy::indexing_slicing)]

#[cfg(any(
    target_arch = "aarch64",
    all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "fma"
    ),
))]
use atome_simd_lane::Lane;

// - structures section                                                               - //

/// Hardware 2-lane `f64` ARM NEON vector leaf (`W = 2`).
///
/// # Operand Order
///
/// `Neon2Lane::fma(self, mul_rhs, add_rhs)` calls `vfmaq_f64(add_rhs.0, self.0, mul_rhs.0)`,
/// using ARM NEON's accumulator-first intrinsic signature to compute `add_rhs + self * mul_rhs`
/// (matching [`Lane::fma`]'s `self * mul_rhs + add_rhs` contract).
#[cfg(target_arch = "aarch64")]
#[derive(Clone, Copy, Debug)]
pub struct Neon2Lane(pub core::arch::aarch64::float64x2_t);

/// Hardware 4-lane `f64` x86-64 AVX2+FMA vector leaf (`W = 4`).
///
/// # Target-Feature Safety Contract
///
/// Gated at compile time on `cfg(all(target_arch = "x86_64", target_feature = "avx2",
/// target_feature = "fma"))` so every intrinsic call matches the active codegen target without
/// per-function `#[target_feature]` wrappers. Callers distributing binaries built with those
/// features enabled must ensure the executing CPU supports both AVX2 and FMA (e.g., via runtime
/// `is_x86_feature_detected!("avx2") && is_x86_feature_detected!("fma")` dispatch before calling
/// code compiled against `Avx2Lane`); executing AVX2/FMA instructions on CPUs lacking those
/// features is undefined behavior (`SIGILL`).
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "fma"
))]
#[derive(Clone, Copy, Debug)]
pub struct Avx2Lane(pub core::arch::x86_64::__m256d);

// - implementations section                                                          - //

#[cfg(target_arch = "aarch64")]
impl Lane for Neon2Lane {
    fn width() -> usize {
        2
    }

    fn splat(x: f64) -> Self {
        // ---------------------------------- UNSAFE ---------------------------------- //
        // SAFETY: `vdupq_n_f64` is pure value broadcast; NEON is mandatory on aarch64.
        let v = unsafe { core::arch::aarch64::vdupq_n_f64(x) };
        // ---------------------------------- UNSAFE ---------------------------------- //
        Self(v)
    }

    fn load(src: &[f64], base: usize) -> Self {
        assert!(
            base.checked_add(2).is_some_and(|end| end <= src.len()),
            "Neon2Lane::load out of bounds"
        );
        // ---------------------------------- UNSAFE ---------------------------------- //
        // SAFETY: Assertion above ensures `base + 2 <= src.len()` with no overflow, so
        // `src.as_ptr().add(base)` is valid for reading 2 contiguous `f64`s (unaligned).
        let v = unsafe { core::arch::aarch64::vld1q_f64(src.as_ptr().add(base)) };
        // ---------------------------------- UNSAFE ---------------------------------- //
        Self(v)
    }

    fn store(self, dst: &mut [f64], base: usize) {
        assert!(
            base.checked_add(2).is_some_and(|end| end <= dst.len()),
            "Neon2Lane::store out of bounds"
        );
        // ---------------------------------- UNSAFE ---------------------------------- //
        // SAFETY: Assertion above ensures `base + 2 <= dst.len()` with no overflow, so
        // `dst.as_mut_ptr().add(base)` is valid for writing 2 contiguous `f64`s.
        unsafe { core::arch::aarch64::vst1q_f64(dst.as_mut_ptr().add(base), self.0) };
        // ---------------------------------- UNSAFE ---------------------------------- //
    }

    fn add(self, rhs: Self) -> Self {
        // ---------------------------------- UNSAFE ---------------------------------- //
        // SAFETY: Pure lane-wise IEEE-754 addition; NEON is mandatory on aarch64.
        let v = unsafe { core::arch::aarch64::vaddq_f64(self.0, rhs.0) };
        // ---------------------------------- UNSAFE ---------------------------------- //
        Self(v)
    }

    fn sub(self, rhs: Self) -> Self {
        // ---------------------------------- UNSAFE ---------------------------------- //
        // SAFETY: Pure lane-wise IEEE-754 subtraction; NEON is mandatory on aarch64.
        let v = unsafe { core::arch::aarch64::vsubq_f64(self.0, rhs.0) };
        // ---------------------------------- UNSAFE ---------------------------------- //
        Self(v)
    }

    fn mul(self, rhs: Self) -> Self {
        // ---------------------------------- UNSAFE ---------------------------------- //
        // SAFETY: Pure lane-wise IEEE-754 multiply; NEON is mandatory on aarch64.
        let v = unsafe { core::arch::aarch64::vmulq_f64(self.0, rhs.0) };
        // ---------------------------------- UNSAFE ---------------------------------- //
        Self(v)
    }

    fn fma(self, mul_rhs: Self, add_rhs: Self) -> Self {
        // ARM NEON `vfmaq_f64` is accumulator-first:
        // `vfmaq_f64(add_rhs, self, mul_rhs)` computes `add_rhs + self * mul_rhs`.
        // ---------------------------------- UNSAFE ---------------------------------- //
        // SAFETY: `vfmaq_f64(a, b, c)` computes `a + b * c`; NEON is mandatory on aarch64.
        let v = unsafe { core::arch::aarch64::vfmaq_f64(add_rhs.0, self.0, mul_rhs.0) };
        // ---------------------------------- UNSAFE ---------------------------------- //
        Self(v)
    }

    fn clamp_low(self, threshold: Self) -> Self {
        // ---------------------------------- UNSAFE ---------------------------------- //
        // SAFETY: Ordered `self > threshold` selects `self`, else `threshold` (matching
        // NaN and signed-zero scalar semantics); NEON is mandatory on aarch64.
        let v = unsafe {
            let mask = core::arch::aarch64::vcgtq_f64(self.0, threshold.0);
            core::arch::aarch64::vbslq_f64(mask, self.0, threshold.0)
        };
        // ---------------------------------- UNSAFE ---------------------------------- //
        Self(v)
    }
}

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "fma"
))]
impl Lane for Avx2Lane {
    fn width() -> usize {
        4
    }

    fn splat(x: f64) -> Self {
        // ---------------------------------- UNSAFE ---------------------------------- //
        // SAFETY: Pure register broadcast; `cfg(target_feature = "avx2")` guarantees AVX2.
        let v = unsafe { core::arch::x86_64::_mm256_set1_pd(x) };
        // ---------------------------------- UNSAFE ---------------------------------- //
        Self(v)
    }

    fn load(src: &[f64], base: usize) -> Self {
        assert!(
            base.checked_add(4).is_some_and(|end| end <= src.len()),
            "Avx2Lane::load out of bounds"
        );
        // ---------------------------------- UNSAFE ---------------------------------- //
        // SAFETY: Assertion above ensures `base + 4 <= src.len()` with no overflow, so
        // `src.as_ptr().add(base)` is valid for reading 4 contiguous `f64`s (unaligned).
        let v = unsafe { core::arch::x86_64::_mm256_loadu_pd(src.as_ptr().add(base)) };
        // ---------------------------------- UNSAFE ---------------------------------- //
        Self(v)
    }

    fn store(self, dst: &mut [f64], base: usize) {
        assert!(
            base.checked_add(4).is_some_and(|end| end <= dst.len()),
            "Avx2Lane::store out of bounds"
        );
        // ---------------------------------- UNSAFE ---------------------------------- //
        // SAFETY: Assertion above ensures `base + 4 <= dst.len()` with no overflow, so
        // `dst.as_mut_ptr().add(base)` is valid for writing 4 contiguous `f64`s.
        unsafe {
            core::arch::x86_64::_mm256_storeu_pd(dst.as_mut_ptr().add(base), self.0)
        };
        // ---------------------------------- UNSAFE ---------------------------------- //
    }

    fn add(self, rhs: Self) -> Self {
        // ---------------------------------- UNSAFE ---------------------------------- //
        // SAFETY: Pure lane-wise addition; AVX2 is statically enabled via `cfg`.
        let v = unsafe { core::arch::x86_64::_mm256_add_pd(self.0, rhs.0) };
        // ---------------------------------- UNSAFE ---------------------------------- //
        Self(v)
    }

    fn sub(self, rhs: Self) -> Self {
        // ---------------------------------- UNSAFE ---------------------------------- //
        // SAFETY: Pure lane-wise subtraction; AVX2 is statically enabled via `cfg`.
        let v = unsafe { core::arch::x86_64::_mm256_sub_pd(self.0, rhs.0) };
        // ---------------------------------- UNSAFE ---------------------------------- //
        Self(v)
    }

    fn mul(self, rhs: Self) -> Self {
        // ---------------------------------- UNSAFE ---------------------------------- //
        // SAFETY: Pure lane-wise multiply; AVX2 is statically enabled via `cfg`.
        let v = unsafe { core::arch::x86_64::_mm256_mul_pd(self.0, rhs.0) };
        // ---------------------------------- UNSAFE ---------------------------------- //
        Self(v)
    }

    fn fma(self, mul_rhs: Self, add_rhs: Self) -> Self {
        // ---------------------------------- UNSAFE ---------------------------------- //
        // SAFETY: Computes `self * mul_rhs + add_rhs`; AVX2+FMA enabled via `cfg`.
        let v =
            unsafe { core::arch::x86_64::_mm256_fmadd_pd(self.0, mul_rhs.0, add_rhs.0) };
        // ---------------------------------- UNSAFE ---------------------------------- //
        Self(v)
    }

    fn clamp_low(self, threshold: Self) -> Self {
        // ---------------------------------- UNSAFE ---------------------------------- //
        // SAFETY: Ordered quiet `self > threshold` selects `self`, else `threshold`
        // (matching NaN and signed-zero scalar semantics); AVX2 enabled via `cfg`.
        let v = unsafe {
            let mask = core::arch::x86_64::_mm256_cmp_pd::<
                { core::arch::x86_64::_CMP_GT_OQ },
            >(self.0, threshold.0);
            core::arch::x86_64::_mm256_blendv_pd(threshold.0, self.0, mask)
        };
        // ---------------------------------- UNSAFE ---------------------------------- //
        Self(v)
    }
}

// ------------------------------------------------------------------------------------ //
// - tests section                                                                    - //
// ------------------------------------------------------------------------------------ //

#[cfg(test)]
mod tests {
    #[cfg(any(
        target_arch = "aarch64",
        all(
            target_arch = "x86_64",
            target_feature = "avx2",
            target_feature = "fma"
        ),
    ))]
    use super::*;
    #[cfg(any(
        target_arch = "aarch64",
        all(
            target_arch = "x86_64",
            target_feature = "avx2",
            target_feature = "fma"
        ),
    ))]
    use atome_simd_lane::{
        ScalarLane, axpy_generic, envelope_accum_step_generic, fma_poly_generic,
        select_clamp_generic,
    };

    #[cfg(any(
        target_arch = "aarch64",
        all(
            target_arch = "x86_64",
            target_feature = "avx2",
            target_feature = "fma"
        ),
    ))]
    const LENGTHS: [usize; 15] = [0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 63, 64, 65];

    #[cfg(any(
        target_arch = "aarch64",
        all(
            target_arch = "x86_64",
            target_feature = "avx2",
            target_feature = "fma"
        ),
    ))]
    fn assert_bits_eq(got: f64, want: f64) {
        if want.is_nan() {
            assert!(got.is_nan(), "expected NaN, got {got:e}");
        } else {
            assert_eq!(
                got.to_bits(),
                want.to_bits(),
                "bit mismatch: got={got:e} ({:#018x}) want={want:e} ({:#018x})",
                got.to_bits(),
                want.to_bits()
            );
        }
    }

    #[cfg(any(
        target_arch = "aarch64",
        all(
            target_arch = "x86_64",
            target_feature = "avx2",
            target_feature = "fma"
        ),
    ))]
    fn edge_values(n: usize) -> Vec<f64> {
        let seed = [
            0.0_f64,
            -0.0_f64,
            1.0_f64,
            -1.0_f64,
            f64::MIN_POSITIVE / 16.0,
            -f64::MIN_POSITIVE / 32.0,
            1.0e150_f64,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
            core::f64::consts::PI,
            -1.0e-12_f64,
        ];
        (0..n)
            .map(|i| seed.get(i % seed.len()).copied().unwrap_or(0.0))
            .collect()
    }

    #[cfg(any(
        target_arch = "aarch64",
        all(
            target_arch = "x86_64",
            target_feature = "avx2",
            target_feature = "fma"
        ),
    ))]
    fn verify_hardware_lane_all_kernels<L: Lane>() {
        let w = L::width();
        for &n in &LENGTHS {
            let x = edge_values(n);
            let y0: Vec<f64> = (0..n)
                .map(|i| {
                    if i % 5 == 0 {
                        -0.0
                    } else {
                        f64::from(u32::try_from(i).unwrap_or(0)) * 0.25 - 1.5
                    }
                })
                .collect();

            // 1. axpy_generic
            let mut ys = y0.clone();
            let mut yv = y0.clone();
            axpy_generic::<ScalarLane>(1.375, &x, &mut ys);
            axpy_generic::<L>(1.375, &x, &mut yv);
            for (g, want) in yv.iter().zip(ys.iter()) {
                assert_bits_eq(*g, *want);
            }

            // 2. fma_poly_generic
            let mut os = vec![0.0; n];
            let mut ov = vec![0.0; n];
            fma_poly_generic::<ScalarLane>(2.5, -0.75, 1.125, &x, &mut os);
            fma_poly_generic::<L>(2.5, -0.75, 1.125, &x, &mut ov);
            for (g, want) in ov.iter().zip(os.iter()) {
                assert_bits_eq(*g, *want);
            }

            // 3. select_clamp_generic (with +0.0, -0.0, and NaN thresholds)
            for floor in [0.0_f64, -0.0_f64, f64::NAN] {
                let mut cs = vec![0.0; n];
                let mut cv = vec![0.0; n];
                select_clamp_generic::<ScalarLane>(floor, &x, &mut cs);
                select_clamp_generic::<L>(floor, &x, &mut cv);
                for (g, want) in cv.iter().zip(cs.iter()) {
                    assert_bits_eq(*g, *want);
                }
            }

            // 4. envelope_accum_step_generic across all full chunks of length `n`
            let a0_s = edge_values(n);
            let a1_s: Vec<f64> = a0_s.iter().map(|v| -v).collect();
            let mut p0_out = y0.clone();
            let mut p1_out = x.clone();
            let b0_s = edge_values(n);
            let b1_s = vec![0.5_f64; n];
            let b2_s = vec![-1.25_f64; n];
            let b3_s = vec![0.25_f64; n];
            let mut base = 0_usize;
            while n - base >= w {
                let mut p0_v = L::load(&p0_out, base);
                let mut p1_v = L::load(&p1_out, base);
                let a0_v = L::load(&a0_s, base);
                let a1_v = L::load(&a1_s, base);
                let b_v = [
                    L::load(&b0_s, base),
                    L::load(&b1_s, base),
                    L::load(&b2_s, base),
                    L::load(&b3_s, base),
                ];
                envelope_accum_step_generic(&mut p0_v, &mut p1_v, a0_v, a1_v, b_v);
                p0_v.store(&mut p0_out, base);
                p1_v.store(&mut p1_out, base);

                for k in 0..w {
                    let idx = base + k;
                    let mut s0 = ScalarLane(y0.get(idx).copied().unwrap_or(0.0));
                    let mut s1 = ScalarLane(x.get(idx).copied().unwrap_or(0.0));
                    envelope_accum_step_generic(
                        &mut s0,
                        &mut s1,
                        ScalarLane(a0_s.get(idx).copied().unwrap_or(0.0)),
                        ScalarLane(a1_s.get(idx).copied().unwrap_or(0.0)),
                        [
                            ScalarLane(b0_s.get(idx).copied().unwrap_or(0.0)),
                            ScalarLane(b1_s.get(idx).copied().unwrap_or(0.0)),
                            ScalarLane(b2_s.get(idx).copied().unwrap_or(0.0)),
                            ScalarLane(b3_s.get(idx).copied().unwrap_or(0.0)),
                        ],
                    );
                    assert_bits_eq(p0_out.get(idx).copied().unwrap_or(0.0), s0.0);
                    assert_bits_eq(p1_out.get(idx).copied().unwrap_or(0.0), s1.0);
                }
                base += w;
            }

            // 5. sub parity on all full chunks
            let mut sub_out = vec![0.0_f64; n];
            let mut base = 0_usize;
            while n - base >= w {
                let va = L::load(&x, base);
                let vb = L::load(&y0, base);
                va.sub(vb).store(&mut sub_out, base);
                for k in 0..w {
                    let idx = base + k;
                    let want = ScalarLane(x.get(idx).copied().unwrap_or(0.0))
                        .sub(ScalarLane(y0.get(idx).copied().unwrap_or(0.0)))
                        .0;
                    assert_bits_eq(sub_out.get(idx).copied().unwrap_or(0.0), want);
                }
                base += w;
            }
        }
    }

    #[cfg(target_arch = "aarch64")]
    #[test]
    fn neon2_matches_scalar_all_four_kernels_and_edge_cases() {
        verify_hardware_lane_all_kernels::<Neon2Lane>();
    }

    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "fma"
    ))]
    #[test]
    fn avx2_matches_scalar_all_four_kernels_and_edge_cases() {
        verify_hardware_lane_all_kernels::<Avx2Lane>();
    }
}

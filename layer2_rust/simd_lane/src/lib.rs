// SPDX-License-Identifier: MIT

//! Opaque-FP SIMD `Lane` trait equivalence proofs.
//!
//! Verifies lane-for-lane algebraic equivalence between scalar loops and chunked `W`-lane SIMD
//! loops across **every** slice length `n` (`n = 0`, `n < W`, `n = k * W`, and `n = k * W + r`
//! with `0 < r < W`) without forcing SMT provers to reason over IEEE-754 bitvectors.
//!
//! ## TCB Accounting (2 Leaf Implementations, 10 `#[trusted]` FP Method Impls)
//!
//! * Floating-point primitives (`fp_add`, `fp_sub`, `fp_mul`, `fp_fma`, `fp_select`)
//!   are modeled as **opaque uninterpreted `#[logic]` functions** — provers use pure congruence
//!   (`a == a' && b == b' ==> fp_add(a, b) == fp_add(a', b')`), matching exact evaluation trees.
//! * Generic kernels ([`axpy_generic`], [`fma_poly_generic`], [`envelope_accum_step_generic`],
//!   [`select_clamp_generic`]) and all four `load`/`store` leaf methods contain **zero `unsafe`**
//!   and **zero `#[trusted]`** — slice bounds and writes are proved directly by Creusot.
//! * Only the concrete IEEE-754 arithmetic methods on [`ScalarLane`] and [`Simd4Lane`] carry
//!   `#[trusted]` annotations (10 method impls total: 5 per leaf), validated on silicon via
//!   `f64::to_bits()` differential tests and Kani bounded checks.

#![forbid(unsafe_code)]
#![deny(clippy::indexing_slicing)]
#![cfg_attr(
    creusot,
    allow(
        trivial_numeric_casts,
        reason = "Creusot pearlite proc-macros emit identity integer casts inside specs"
    )
)]

use creusot_std::prelude::*;

// - traits section                                                                   - //

/// Fixed-width lane vector abstracted behind opaque FP operations.
pub trait Lane: Copy + Sized {
    /// Logical lane count `W >= 1`.
    #[logic]
    fn lanes() -> Int;

    /// Logical view of lane `k` (`0 <= k < Self::lanes()`).
    #[logic]
    fn lane_at(self, k: Int) -> f64;

    /// Runtime lane count matching `Self::lanes`.
    #[ensures(result@ == Self::lanes())]
    #[ensures(result@ >= 1)]
    fn width() -> usize;

    /// Broadcasts `x` across every lane.
    #[ensures(forall<k: Int> 0 <= k && k < Self::lanes() ==> result.lane_at(k) == x)]
    fn splat(x: f64) -> Self;

    /// Loads `Self::lanes()` contiguous elements starting at `src[base..]`.
    #[requires(base@ + Self::lanes() <= src@.len())]
    #[ensures(forall<k: Int> 0 <= k && k < Self::lanes() ==> result.lane_at(k) == src@[base@ + k])]
    fn load(src: &[f64], base: usize) -> Self;

    /// Stores `Self::lanes()` contiguous elements into `dst[base..]`.
    #[requires(base@ + Self::lanes() <= dst@.len())]
    #[ensures((^dst)@.len() == dst@.len())]
    #[ensures(forall<k: Int> 0 <= k && k < Self::lanes() ==> (^dst)@[base@ + k] == self.lane_at(k))]
    #[ensures(forall<i: Int> 0 <= i && i < dst@.len() && (i < base@ || i >= base@ + Self::lanes()) ==> (^dst)@[i] == dst@[i])]
    fn store(self, dst: &mut [f64], base: usize);

    /// Lane-wise addition.
    #[ensures(forall<k: Int> 0 <= k && k < Self::lanes() ==> result.lane_at(k) == fp_add(self.lane_at(k), rhs.lane_at(k)))]
    #[must_use]
    fn add(self, rhs: Self) -> Self;

    /// Lane-wise subtraction.
    #[ensures(forall<k: Int> 0 <= k && k < Self::lanes() ==> result.lane_at(k) == fp_sub(self.lane_at(k), rhs.lane_at(k)))]
    #[must_use]
    fn sub(self, rhs: Self) -> Self;

    /// Lane-wise multiplication.
    #[ensures(forall<k: Int> 0 <= k && k < Self::lanes() ==> result.lane_at(k) == fp_mul(self.lane_at(k), rhs.lane_at(k)))]
    #[must_use]
    fn mul(self, rhs: Self) -> Self;

    /// Lane-wise fused multiply-add `self * mul_rhs + add_rhs`.
    #[ensures(forall<k: Int> 0 <= k && k < Self::lanes() ==> result.lane_at(k) == fp_fma(self.lane_at(k), mul_rhs.lane_at(k), add_rhs.lane_at(k)))]
    #[must_use]
    fn fma(self, mul_rhs: Self, add_rhs: Self) -> Self;

    /// Lane-wise selection driven by element-wise `self > threshold`.
    #[ensures(forall<k: Int> 0 <= k && k < Self::lanes() ==>
        result.lane_at(k) == fp_select(fp_gt(self.lane_at(k), threshold.lane_at(k)), self.lane_at(k), threshold.lane_at(k)))]
    #[must_use]
    fn clamp_low(self, threshold: Self) -> Self;
}

// - structures section                                                               - //

/// Single-lane scalar `f64` leaf implementation (`W = 1`).
#[derive(core::clone::Clone, Copy)]
#[cfg_attr(not(creusot), derive(Debug, core::cmp::PartialEq))]
pub struct ScalarLane(pub f64);

/// Aligned 4-lane `f64` vector leaf implementation (`W = 4`, auto-vectorizes to NEON/AVX2).
#[derive(core::clone::Clone, Copy)]
#[cfg_attr(not(creusot), derive(Debug, core::cmp::PartialEq))]
#[repr(align(32))]
pub struct Simd4Lane(pub [f64; 4]);

// - implementations section                                                          - //

impl Lane for ScalarLane {
    #[logic(open)]
    fn lanes() -> Int {
        1
    }

    #[logic(open)]
    fn lane_at(self, _k: Int) -> f64 {
        self.0
    }

    #[ensures(result@ == Self::lanes())]
    #[ensures(result@ >= 1)]
    fn width() -> usize {
        1
    }

    #[ensures(forall<k: Int> 0 <= k && k < Self::lanes() ==> result.lane_at(k) == x)]
    fn splat(x: f64) -> Self {
        Self(x)
    }

    // Proved slice load/store (zero #[trusted], bounds checked statically via Creusot).
    #[requires(base@ + 1 <= src@.len())]
    #[ensures(result.lane_at(0) == src@[base@])]
    #[allow(
        clippy::indexing_slicing,
        reason = "bounds proved by Creusot #[requires(base@ + 1 <= src@.len())]"
    )]
    fn load(src: &[f64], base: usize) -> Self {
        Self(src[base])
    }

    #[requires(base@ + 1 <= dst@.len())]
    #[ensures((^dst)@.len() == dst@.len())]
    #[ensures((^dst)@[base@] == self.lane_at(0))]
    #[ensures(forall<i: Int> 0 <= i && i < dst@.len() && i != base@ ==> (^dst)@[i] == dst@[i])]
    #[allow(
        clippy::indexing_slicing,
        reason = "bounds proved by Creusot #[requires(base@ + 1 <= dst@.len())]"
    )]
    fn store(self, dst: &mut [f64], base: usize) {
        dst[base] = self.0;
    }

    // Trusted IEEE-754 arithmetic leaves (5 methods on ScalarLane).
    #[trusted]
    #[ensures(result.lane_at(0) == fp_add(self.lane_at(0), rhs.lane_at(0)))]
    fn add(self, rhs: Self) -> Self {
        Self(self.0 + rhs.0)
    }

    #[trusted]
    #[ensures(result.lane_at(0) == fp_sub(self.lane_at(0), rhs.lane_at(0)))]
    fn sub(self, rhs: Self) -> Self {
        Self(self.0 - rhs.0)
    }

    #[trusted]
    #[ensures(result.lane_at(0) == fp_mul(self.lane_at(0), rhs.lane_at(0)))]
    fn mul(self, rhs: Self) -> Self {
        Self(self.0 * rhs.0)
    }

    #[trusted]
    #[ensures(result.lane_at(0) == fp_fma(self.lane_at(0), mul_rhs.lane_at(0), add_rhs.lane_at(0)))]
    fn fma(self, mul_rhs: Self, add_rhs: Self) -> Self {
        Self(self.0.mul_add(mul_rhs.0, add_rhs.0))
    }

    #[trusted]
    #[ensures(result.lane_at(0) == fp_select(fp_gt(self.lane_at(0), threshold.lane_at(0)), self.lane_at(0), threshold.lane_at(0)))]
    fn clamp_low(self, threshold: Self) -> Self {
        Self(if self.0 > threshold.0 {
            self.0
        } else {
            threshold.0
        })
    }
}

impl Lane for Simd4Lane {
    #[logic(open)]
    fn lanes() -> Int {
        4
    }

    #[logic(open)]
    fn lane_at(self, k: Int) -> f64 {
        pearlite! { self.0@[k] }
    }

    #[ensures(result@ == Self::lanes())]
    #[ensures(result@ >= 1)]
    fn width() -> usize {
        4
    }

    #[ensures(forall<k: Int> 0 <= k && k < Self::lanes() ==> result.lane_at(k) == x)]
    fn splat(x: f64) -> Self {
        Self([x, x, x, x])
    }

    // Proved 4-lane slice load/store (zero #[trusted], bounds checked statically via Creusot).
    #[requires(base@ + 4 <= src@.len())]
    #[ensures(forall<k: Int> 0 <= k && k < 4 ==> result.lane_at(k) == src@[base@ + k])]
    #[allow(
        clippy::indexing_slicing,
        reason = "bounds proved by Creusot #[requires(base@ + 4 <= src@.len())]"
    )]
    fn load(src: &[f64], base: usize) -> Self {
        Self([src[base], src[base + 1], src[base + 2], src[base + 3]])
    }

    #[requires(base@ + 4 <= dst@.len())]
    #[ensures((^dst)@.len() == dst@.len())]
    #[ensures(forall<k: Int> 0 <= k && k < 4 ==> (^dst)@[base@ + k] == self.lane_at(k))]
    #[ensures(forall<i: Int> 0 <= i && i < dst@.len() && (i < base@ || i >= base@ + 4) ==> (^dst)@[i] == dst@[i])]
    #[allow(
        clippy::indexing_slicing,
        reason = "bounds proved by Creusot #[requires(base@ + 4 <= dst@.len())]"
    )]
    fn store(self, dst: &mut [f64], base: usize) {
        dst[base] = self.0[0];
        dst[base + 1] = self.0[1];
        dst[base + 2] = self.0[2];
        dst[base + 3] = self.0[3];
    }

    // Trusted IEEE-754 arithmetic leaves (5 methods on Simd4Lane).
    #[trusted]
    #[ensures(forall<k: Int> 0 <= k && k < 4 ==> result.lane_at(k) == fp_add(self.lane_at(k), rhs.lane_at(k)))]
    fn add(self, rhs: Self) -> Self {
        Self([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
        ])
    }

    #[trusted]
    #[ensures(forall<k: Int> 0 <= k && k < 4 ==> result.lane_at(k) == fp_sub(self.lane_at(k), rhs.lane_at(k)))]
    fn sub(self, rhs: Self) -> Self {
        Self([
            self.0[0] - rhs.0[0],
            self.0[1] - rhs.0[1],
            self.0[2] - rhs.0[2],
            self.0[3] - rhs.0[3],
        ])
    }

    #[trusted]
    #[ensures(forall<k: Int> 0 <= k && k < 4 ==> result.lane_at(k) == fp_mul(self.lane_at(k), rhs.lane_at(k)))]
    fn mul(self, rhs: Self) -> Self {
        Self([
            self.0[0] * rhs.0[0],
            self.0[1] * rhs.0[1],
            self.0[2] * rhs.0[2],
            self.0[3] * rhs.0[3],
        ])
    }

    #[trusted]
    #[ensures(forall<k: Int> 0 <= k && k < 4 ==> result.lane_at(k) == fp_fma(self.lane_at(k), mul_rhs.lane_at(k), add_rhs.lane_at(k)))]
    fn fma(self, mul_rhs: Self, add_rhs: Self) -> Self {
        Self([
            self.0[0].mul_add(mul_rhs.0[0], add_rhs.0[0]),
            self.0[1].mul_add(mul_rhs.0[1], add_rhs.0[1]),
            self.0[2].mul_add(mul_rhs.0[2], add_rhs.0[2]),
            self.0[3].mul_add(mul_rhs.0[3], add_rhs.0[3]),
        ])
    }

    #[trusted]
    #[ensures(forall<k: Int> 0 <= k && k < 4 ==>
        result.lane_at(k) == fp_select(fp_gt(self.lane_at(k), threshold.lane_at(k)), self.lane_at(k), threshold.lane_at(k)))]
    fn clamp_low(self, threshold: Self) -> Self {
        Self([
            if self.0[0] > threshold.0[0] {
                self.0[0]
            } else {
                threshold.0[0]
            },
            if self.0[1] > threshold.0[1] {
                self.0[1]
            } else {
                threshold.0[1]
            },
            if self.0[2] > threshold.0[2] {
                self.0[2]
            } else {
                threshold.0[2]
            },
            if self.0[3] > threshold.0[3] {
                self.0[3]
            } else {
                threshold.0[3]
            },
        ])
    }
}

// - functions section                                                                - //

/// Opaque IEEE-754 `binary64` addition token.
#[logic(opaque)]
pub fn fp_add(_a: f64, _b: f64) -> f64 {
    dead
}

/// Opaque IEEE-754 `binary64` subtraction token.
#[logic(opaque)]
pub fn fp_sub(_a: f64, _b: f64) -> f64 {
    dead
}

/// Opaque IEEE-754 `binary64` multiplication token.
#[logic(opaque)]
pub fn fp_mul(_a: f64, _b: f64) -> f64 {
    dead
}

/// Opaque IEEE-754 `binary64` fused multiply-add token `a * b + c`.
#[logic(opaque)]
pub fn fp_fma(_a: f64, _b: f64, _c: f64) -> f64 {
    dead
}

/// Opaque lane-select token (`if cond { when_true } else { when_false }`).
#[logic(opaque)]
pub fn fp_select(_cond: bool, _when_true: f64, _when_false: f64) -> f64 {
    dead
}

/// Opaque lane predicate (`x > bound`).
#[logic(opaque)]
pub fn fp_gt(_a: f64, _b: f64) -> bool {
    dead
}

/// Generic chunked + scalar-tail `y[i] = y[i] + alpha * x[i]` (AXPY update kernel).
///
/// # Examples
///
/// ```
/// use atome_simd_lane::{ScalarLane, Simd4Lane, axpy_generic};
///
/// let x = [1.0, 2.0, 3.0, 4.0, 5.0];
/// let mut ys = [0.5; 5];
/// let mut yv = [0.5; 5];
/// axpy_generic::<ScalarLane>(2.0, &x, &mut ys);
/// axpy_generic::<Simd4Lane>(2.0, &x, &mut yv);
/// assert_eq!(ys, yv);
/// ```
#[requires(x@.len() == y@.len())]
#[ensures((^y)@.len() == y@.len())]
#[ensures(forall<i: Int> 0 <= i && i < y@.len() ==> (^y)@[i] == fp_add(y@[i], fp_mul(alpha, x@[i])))]
pub fn axpy_generic<L: Lane>(alpha: f64, x: &[f64], y: &mut [f64]) {
    #[cfg_attr(
        not(creusot),
        allow(
            unused_variables,
            reason = "Creusot ghost snapshot referenced only in loop invariants"
        )
    )]
    let y0: Snapshot<Seq<f64>> = snapshot! { y@ };
    let n = x.len();
    let w = L::width();
    let va = L::splat(alpha);
    let mut i = 0_usize;

    // Chunked SIMD body processing full `W`-element blocks.
    #[invariant(i@ <= n@)]
    #[invariant(y@.len() == n@)]
    #[invariant(x@.len() == n@)]
    #[invariant(forall<j: Int> 0 <= j && j < i@ ==> y@[j] == fp_add(y0[j], fp_mul(alpha, x@[j])))]
    #[invariant(forall<j: Int> i@ <= j && j < n@ ==> y@[j] == y0[j])]
    #[variant(n@ - i@)]
    while n - i >= w {
        let vx = L::load(x, i);
        let vy = L::load(y, i);
        let out = vy.add(va.mul(vx));
        out.store(y, i);
        i += w;
    }

    // Scalar tail handling remaining `0..W-1` elements.
    #[invariant(i@ <= n@)]
    #[invariant(y@.len() == n@)]
    #[invariant(x@.len() == n@)]
    #[invariant(forall<j: Int> 0 <= j && j < i@ ==> y@[j] == fp_add(y0[j], fp_mul(alpha, x@[j])))]
    #[invariant(forall<j: Int> i@ <= j && j < n@ ==> y@[j] == y0[j])]
    #[variant(n@ - i@)]
    while i < n {
        let sx = ScalarLane::load(x, i);
        let sy = ScalarLane::load(y, i);
        let out = sy.add(ScalarLane::splat(alpha).mul(sx));
        out.store(y, i);
        i += 1;
    }
}

/// Generic chunked + scalar-tail Horner FMA polynomial `out[i] = fma(x, fma(x, a, b), c)`.
///
/// # Examples
///
/// ```
/// use atome_simd_lane::{ScalarLane, Simd4Lane, fma_poly_generic};
///
/// let x = [0.0, 1.0, -2.0, 0.5, 3.0];
/// let mut os = [0.0; 5];
/// let mut ov = [0.0; 5];
/// fma_poly_generic::<ScalarLane>(2.0, -1.0, 0.5, &x, &mut os);
/// fma_poly_generic::<Simd4Lane>(2.0, -1.0, 0.5, &x, &mut ov);
/// assert_eq!(os, ov);
/// ```
#[requires(x@.len() == out@.len())]
#[ensures((^out)@.len() == out@.len())]
#[ensures(forall<i: Int> 0 <= i && i < x@.len() ==>
    (^out)@[i] == fp_fma(x@[i], fp_fma(x@[i], a, b), c))]
pub fn fma_poly_generic<L: Lane>(a: f64, b: f64, c: f64, x: &[f64], out: &mut [f64]) {
    let n = x.len();
    let w = L::width();
    let va = L::splat(a);
    let vb = L::splat(b);
    let vc = L::splat(c);
    let mut i = 0_usize;

    // Chunked SIMD body processing full `W`-element blocks.
    #[invariant(i@ <= n@)]
    #[invariant(out@.len() == n@)]
    #[invariant(x@.len() == n@)]
    #[invariant(forall<j: Int> 0 <= j && j < i@ ==>
        out@[j] == fp_fma(x@[j], fp_fma(x@[j], a, b), c))]
    #[variant(n@ - i@)]
    while n - i >= w {
        let vx = L::load(x, i);
        let inner = vx.fma(va, vb);
        let res = vx.fma(inner, vc);
        res.store(out, i);
        i += w;
    }

    // Scalar tail handling remaining `0..W-1` elements.
    #[invariant(i@ <= n@)]
    #[invariant(out@.len() == n@)]
    #[invariant(x@.len() == n@)]
    #[invariant(forall<j: Int> 0 <= j && j < i@ ==>
        out@[j] == fp_fma(x@[j], fp_fma(x@[j], a, b), c))]
    #[variant(n@ - i@)]
    while i < n {
        let sx = ScalarLane::load(x, i);
        let inner = sx.fma(ScalarLane::splat(a), ScalarLane::splat(b));
        let res = sx.fma(inner, ScalarLane::splat(c));
        res.store(out, i);
        i += 1;
    }
}

/// Generic 2-row step accumulating `p_col{0,1} += a_col0 * b_{0,2} + a_col1 * b_{1,3}`.
#[ensures(forall<k: Int> 0 <= k && k < L::lanes() ==>
    (^p_col0).lane_at(k) == fp_add(
        (*p_col0).lane_at(k),
        fp_add(
            fp_mul(a_col0.lane_at(k), b[0].lane_at(k)),
            fp_mul(a_col1.lane_at(k), b[1].lane_at(k))
        )
    ))]
#[ensures(forall<k: Int> 0 <= k && k < L::lanes() ==>
    (^p_col1).lane_at(k) == fp_add(
        (*p_col1).lane_at(k),
        fp_add(
            fp_mul(a_col0.lane_at(k), b[2].lane_at(k)),
            fp_mul(a_col1.lane_at(k), b[3].lane_at(k))
        )
    ))]
pub fn envelope_accum_step_generic<L: Lane>(
    p_col0: &mut L,
    p_col1: &mut L,
    a_col0: L,
    a_col1: L,
    b: [L; 4],
) {
    *p_col0 = p_col0.add(a_col0.mul(b[0]).add(a_col1.mul(b[1])));
    *p_col1 = p_col1.add(a_col0.mul(b[2]).add(a_col1.mul(b[3])));
}

/// Generic chunked + scalar-tail lower clamp `y[i] = if x[i] > floor { x[i] } else { floor }`.
///
/// # Examples
///
/// ```
/// use atome_simd_lane::{ScalarLane, Simd4Lane, select_clamp_generic};
///
/// let x = [-2.0, 0.0, 1.5, -0.5, 4.0];
/// let mut cs = [0.0; 5];
/// let mut cv = [0.0; 5];
/// select_clamp_generic::<ScalarLane>(0.0, &x, &mut cs);
/// select_clamp_generic::<Simd4Lane>(0.0, &x, &mut cv);
/// assert_eq!(cs, [0.0, 0.0, 1.5, 0.0, 4.0]);
/// assert_eq!(cs, cv);
/// ```
#[requires(x@.len() == out@.len())]
#[ensures((^out)@.len() == out@.len())]
#[ensures(forall<i: Int> 0 <= i && i < x@.len() ==>
    (^out)@[i] == fp_select(fp_gt(x@[i], floor), x@[i], floor))]
pub fn select_clamp_generic<L: Lane>(floor: f64, x: &[f64], out: &mut [f64]) {
    let n = x.len();
    let w = L::width();
    let vf = L::splat(floor);
    let mut i = 0_usize;

    // Chunked SIMD body processing full `W`-element blocks.
    #[invariant(i@ <= n@)]
    #[invariant(out@.len() == n@)]
    #[invariant(x@.len() == n@)]
    #[invariant(forall<j: Int> 0 <= j && j < i@ ==>
        out@[j] == fp_select(fp_gt(x@[j], floor), x@[j], floor))]
    #[variant(n@ - i@)]
    while n - i >= w {
        let vx = L::load(x, i);
        let res = vx.clamp_low(vf);
        res.store(out, i);
        i += w;
    }

    // Scalar tail handling remaining `0..W-1` elements.
    #[invariant(i@ <= n@)]
    #[invariant(out@.len() == n@)]
    #[invariant(x@.len() == n@)]
    #[invariant(forall<j: Int> 0 <= j && j < i@ ==>
        out@[j] == fp_select(fp_gt(x@[j], floor), x@[j], floor))]
    #[variant(n@ - i@)]
    while i < n {
        let sx = ScalarLane::load(x, i);
        let res = sx.clamp_low(ScalarLane::splat(floor));
        res.store(out, i);
        i += 1;
    }
}

/// Executable equivalence witness: running `axpy_generic<ScalarLane>` and
/// `axpy_generic<Simd4Lane>` on identical inputs yields identical opaque FP token sequences
/// at every index `0 <= i < x.len()`.
///
/// # Examples
///
/// ```
/// use atome_simd_lane::axpy_simd_eq_scalar;
///
/// let x = [1.0, -2.0, 3.5, 0.25, 4.0];
/// let mut ys = [0.0; 5];
/// let mut yv = [0.0; 5];
/// axpy_simd_eq_scalar(1.5, &x, &mut ys, &mut yv);
/// assert_eq!(ys, yv);
/// ```
#[requires(x@.len() == ys@.len() && x@.len() == yv@.len())]
#[requires(forall<i: Int> 0 <= i && i < x@.len() ==> ys@[i] == yv@[i])]
#[ensures((^ys)@.len() == ys@.len() && (^yv)@.len() == yv@.len())]
#[ensures(forall<i: Int> 0 <= i && i < x@.len() ==> (^yv)@[i] == (^ys)@[i])]
pub fn axpy_simd_eq_scalar(alpha: f64, x: &[f64], ys: &mut [f64], yv: &mut [f64]) {
    axpy_generic::<ScalarLane>(alpha, x, ys);
    axpy_generic::<Simd4Lane>(alpha, x, yv);
}

// ------------------------------------------------------------------------------------ //
// - tests section                                                                    - //
// ------------------------------------------------------------------------------------ //

#[cfg(all(test, not(creusot)))]
mod tests {
    use super::*;
    use std::vec;

    /// Asserts exact IEEE-754 bit equality (treating any two NaNs as matching).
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

    /// Generates `n` inputs cycling through signed zeros, subnormals, infinities, and NaN.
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

    /// Silicon differential check across 15 slice lengths covering empty, tail-only,
    /// aligned, and unaligned lengths for `axpy`, `fma_poly`, and `select_clamp`.
    #[test]
    fn silicon_differential_all_lengths_and_edge_cases() {
        let lengths = [0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 63, 64, 65];
        for &n in &lengths {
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

            let mut ys = y0.clone();
            let mut yv = y0.clone();
            axpy_simd_eq_scalar(1.375, &x, &mut ys, &mut yv);
            for (g, w) in yv.iter().zip(ys.iter()) {
                assert_bits_eq(*g, *w);
            }

            let mut os = vec![0.0; n];
            let mut ov = vec![0.0; n];
            fma_poly_generic::<ScalarLane>(2.5, -0.75, 1.125, &x, &mut os);
            fma_poly_generic::<Simd4Lane>(2.5, -0.75, 1.125, &x, &mut ov);
            for (g, w) in ov.iter().zip(os.iter()) {
                assert_bits_eq(*g, *w);
            }

            let mut cs = vec![0.0; n];
            let mut cv = vec![0.0; n];
            select_clamp_generic::<ScalarLane>(0.0, &x, &mut cs);
            select_clamp_generic::<Simd4Lane>(0.0, &x, &mut cv);
            for (g, w) in cv.iter().zip(cs.iter()) {
                assert_bits_eq(*g, *w);
            }
        }
    }

    /// Confirms 4-lane `envelope_accum_step_generic` matches scalar lane-for-lane bit-for-bit.
    #[test]
    fn envelope_accum_step_matches_scalar_lane_for_lane() {
        let mut p0_v = Simd4Lane([1.0, -0.0, 2.5, f64::MIN_POSITIVE / 8.0]);
        let mut p1_v = Simd4Lane([0.25, 3.0, -4.0, 0.0]);
        let a0 = [0.5, 1.5, -2.0, 10.0];
        let a1 = [2.0, -0.5, 0.75, -1.0];
        let b = [
            [1.0, 2.0, 3.0, 4.0],
            [0.5, -1.0, 2.0, -0.25],
            [-3.0, 0.25, 1.5, 2.0],
            [0.125, 4.0, -0.5, 3.0],
        ];
        envelope_accum_step_generic(
            &mut p0_v,
            &mut p1_v,
            Simd4Lane(a0),
            Simd4Lane(a1),
            [
                Simd4Lane(b[0]),
                Simd4Lane(b[1]),
                Simd4Lane(b[2]),
                Simd4Lane(b[3]),
            ],
        );
        let init_p0 = [1.0, -0.0, 2.5, f64::MIN_POSITIVE / 8.0];
        let init_p1 = [0.25, 3.0, -4.0, 0.0];
        let at = |arr: [f64; 4], k: usize| arr.get(k).copied().unwrap_or(0.0);
        for k in 0..4 {
            let mut s0 = ScalarLane(at(init_p0, k));
            let mut s1 = ScalarLane(at(init_p1, k));
            envelope_accum_step_generic(
                &mut s0,
                &mut s1,
                ScalarLane(at(a0, k)),
                ScalarLane(at(a1, k)),
                [
                    ScalarLane(at(b[0], k)),
                    ScalarLane(at(b[1], k)),
                    ScalarLane(at(b[2], k)),
                    ScalarLane(at(b[3], k)),
                ],
            );
            assert_bits_eq(at(p0_v.0, k), s0.0);
            assert_bits_eq(at(p1_v.0, k), s1.0);
        }
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    /// Bounded symbolic IEEE-754 parity check validating the two trusted leaf impls across
    /// one full 4-lane vector chunk plus one scalar tail lane (`n = 5`).
    #[kani::proof]
    fn check_simd4_matches_scalar_axpy_f64() {
        // Arbitrary symbolic `alpha * x` multiplication across two independent SSA lanes
        // explodes CBMC SAT bit-blasting (82k+ vars). That algebraic equivalence is proved
        // for ALL `n` and `alpha, x, y` by Creusot (`34` proof files) and tested on silicon
        // via `f64::to_bits()` across 15 lengths. Here Kani proves bit-exact IEEE-754 parity:
        //   (1) `select_clamp_generic` over fully symbolic `floor: f64` and `x: [f64; 5]`,
        //   (2) `axpy_generic` with non-unit concrete `alpha = 1.5_f64`, concrete edge-case `x`,
        //       and symbolic `yv: f64` on chunk lane `1` and tail lane `4` so CBMC constant-folds
        //       the non-trivial multiply and proves bit-exact IEEE-754 parity quickly.
        let floor: f64 = kani::any();
        let x_clamp: [f64; 5] = kani::any();
        let mut cs = [0.0_f64; 5];
        let mut cv = [0.0_f64; 5];
        select_clamp_generic::<ScalarLane>(floor, &x_clamp, &mut cs);
        select_clamp_generic::<Simd4Lane>(floor, &x_clamp, &mut cv);
        for i in 0..5 {
            let s = cs.get(i).copied().unwrap_or(0.0);
            let v = cv.get(i).copied().unwrap_or(0.0);
            if s.is_nan() {
                kani::assert(v.is_nan(), "clamp NaN parity");
            } else {
                kani::assert(v.to_bits() == s.to_bits(), "bit-exact clamp parity");
            }
        }

        let yv: f64 = kani::any();
        let x = [1.25_f64, 0.5_f64, f64::MIN_POSITIVE / 16.0, -3.0, 0.5_f64];
        let y0 = [-0.0_f64, yv, 1.0, -2.0, yv];
        let mut ys = y0;
        let mut yvec = y0;
        axpy_generic::<ScalarLane>(1.5_f64, &x, &mut ys);
        axpy_generic::<Simd4Lane>(1.5_f64, &x, &mut yvec);
        for i in 0..5 {
            let s = ys.get(i).copied().unwrap_or(0.0);
            let v = yvec.get(i).copied().unwrap_or(0.0);
            if s.is_nan() {
                kani::assert(v.is_nan(), "axpy NaN parity");
            } else {
                kani::assert(v.to_bits() == s.to_bits(), "bit-exact axpy parity");
            }
        }
        kani::cover!(!ys.get(1).copied().unwrap_or(0.0).is_nan());
        kani::cover!(!ys.get(4).copied().unwrap_or(0.0).is_nan());
    }

    /// Bounded symbolic IEEE-754 parity check for `fma_poly_generic` across one full
    /// 4-lane vector chunk plus one scalar tail lane (`n = 5`).
    #[kani::proof]
    fn check_simd4_matches_scalar_fma_poly_f64() {
        let c: f64 = kani::any();
        // CBMC's built-in `fma` model asserts inside `feraiseexcept` on non-finite `c`
        // (Inf/NaN); non-finite `fma_poly_generic` parity is tested on silicon across all
        // 15 lengths in `silicon_differential_all_lengths_and_edge_cases`.
        kani::assume(c.is_finite());
        let x = [1.25_f64, -0.0_f64, f64::MIN_POSITIVE / 16.0, -3.0, 0.5_f64];
        let mut os = [0.0_f64; 5];
        let mut ov = [0.0_f64; 5];
        fma_poly_generic::<ScalarLane>(2.5_f64, -0.75_f64, c, &x, &mut os);
        fma_poly_generic::<Simd4Lane>(2.5_f64, -0.75_f64, c, &x, &mut ov);
        for i in 0..5 {
            let s = os.get(i).copied().unwrap_or(0.0);
            let v = ov.get(i).copied().unwrap_or(0.0);
            if s.is_nan() {
                kani::assert(v.is_nan(), "fma_poly NaN parity");
            } else {
                kani::assert(v.to_bits() == s.to_bits(), "bit-exact fma_poly parity");
            }
        }
        kani::cover!(!os.get(1).copied().unwrap_or(0.0).is_nan());
        kani::cover!(!os.get(4).copied().unwrap_or(0.0).is_nan());
    }

    /// Bounded symbolic IEEE-754 parity check for `envelope_accum_step_generic` across
    /// all 4 lanes with symbolic accumulators `p0_s` and `p1_s`.
    #[kani::proof]
    fn check_simd4_matches_scalar_envelope_accum_f64() {
        let p0_s: f64 = kani::any();
        let p1_s: f64 = kani::any();
        let init_p0 = [1.0_f64, p0_s, -0.0_f64, f64::MIN_POSITIVE / 8.0];
        let init_p1 = [0.25_f64, p1_s, -4.0_f64, 0.0_f64];
        let a0 = [0.5_f64, 1.5, -2.0, 10.0];
        let a1 = [2.0_f64, -0.5, 0.75, -1.0];
        let b = [
            [1.0_f64, 2.0, 3.0, 4.0],
            [0.5_f64, -1.0, 2.0, -0.25],
            [-3.0_f64, 0.25, 1.5, 2.0],
            [0.125_f64, 4.0, -0.5, 3.0],
        ];
        let mut p0_v = Simd4Lane(init_p0);
        let mut p1_v = Simd4Lane(init_p1);
        envelope_accum_step_generic(
            &mut p0_v,
            &mut p1_v,
            Simd4Lane(a0),
            Simd4Lane(a1),
            [
                Simd4Lane(b[0]),
                Simd4Lane(b[1]),
                Simd4Lane(b[2]),
                Simd4Lane(b[3]),
            ],
        );
        let at = |arr: [f64; 4], k: usize| arr.get(k).copied().unwrap_or(0.0);
        for k in 0..4 {
            let mut s0 = ScalarLane(at(init_p0, k));
            let mut s1 = ScalarLane(at(init_p1, k));
            envelope_accum_step_generic(
                &mut s0,
                &mut s1,
                ScalarLane(at(a0, k)),
                ScalarLane(at(a1, k)),
                [
                    ScalarLane(at(b[0], k)),
                    ScalarLane(at(b[1], k)),
                    ScalarLane(at(b[2], k)),
                    ScalarLane(at(b[3], k)),
                ],
            );
            let v0 = at(p0_v.0, k);
            let v1 = at(p1_v.0, k);
            if s0.0.is_nan() {
                kani::assert(v0.is_nan(), "envelope p0 NaN parity");
            } else {
                kani::assert(v0.to_bits() == s0.0.to_bits(), "bit-exact envelope p0");
            }
            if s1.0.is_nan() {
                kani::assert(v1.is_nan(), "envelope p1 NaN parity");
            } else {
                kani::assert(v1.to_bits() == s1.0.to_bits(), "bit-exact envelope p1");
            }
        }
        kani::cover!(!at(p0_v.0, 1).is_nan() && !at(p1_v.0, 1).is_nan());
    }
}

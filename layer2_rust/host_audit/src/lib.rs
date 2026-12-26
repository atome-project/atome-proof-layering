// SPDX-License-Identifier: MIT

//! Verified host-driver typestate, checked indexing, and lifetime-bound cache sharing.
//!
//! Provides the five structural patterns that eliminate empty-`Vec` sentinel panics,
//! raw pointer cache keys, unchecked flat offsets, and unverified float-to-index seams:
//!
//! 1. [`WithinGroupStorage`] — exhaustive enum replacing empty-`Vec` sentinels (`Full` vs
//!    `SteadyCompact`), making full-only indexing on a compact operator unrepresentable.
//! 2. [`CmfdController`] — bounded finite-state cycle controller proving monotone step counts,
//!    bounded coarse renewals, strict termination, and mode-safe fallback transitions.
//! 3. [`BatchedLaneLayout`] — overflow-checked `(lane, group)` offset arithmetic and
//!    bounds-checked slice indexing (`clippy::indexing_slicing` denied crate-wide).
//! 4. [`SharedXsLease`] — borrow-checked lifetime wrapper replacing raw pointer-address cache
//!    keys (`unsafe_code` forbidden workspace-wide).
//! 5. [`ValidatedGrid`] (`mod witness`) + [`FloatLookupOps`] / [`lookup_interval_clamped`] —
//!    strict submodule-encapsulated witness type paired with a zero-`#[trusted]` opaque FP
//!    trait and safe integer bounds guard for float-to-index transitions.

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

// - enumerations section                                                             - //

/// Exhaustive storage discriminant replacing empty-`Vec` sentinel fields.
///
/// Eliminates empty-`Vec` sentinel fields so callers cannot accidentally index
/// full-only operator arrays on a steady compact state.
///
/// # Examples
///
/// ```
/// use atome_host_audit::WithinGroupStorage;
///
/// let compact: WithinGroupStorage<u32, u32> = WithinGroupStorage::SteadyCompact(vec![10, 20]);
/// assert!(compact.is_steady_compact());
/// assert_eq!(compact.compact_groups(), 2);
/// assert_eq!(compact.get_compact(1), Some(&20));
/// assert_eq!(compact.get_full(0), None);
/// ```
#[derive(core::clone::Clone)]
#[cfg_attr(not(creusot), derive(Debug, core::cmp::PartialEq, core::cmp::Eq))]
pub enum WithinGroupStorage<F, C> {
    /// Both full operator arrays and compact steady-state arrays are populated.
    Full {
        /// Full-mode per-group operator entries.
        ops: Vec<F>,
        /// Compact steady-state per-group operator entries.
        compact: Vec<C>,
    },
    /// Only compact steady-state per-group arrays are populated.
    SteadyCompact(Vec<C>),
}

/// Lifecycle phase of a host-driven CMFD nonlinear cycle.
#[derive(core::clone::Clone, Copy)]
#[cfg_attr(not(creusot), derive(Debug, core::cmp::PartialEq, core::cmp::Eq))]
pub enum CmfdPhase {
    /// Actively iterating coarse/fine nonlinear updates.
    Active,
    /// Coarse matrix renewal requested for the next iteration.
    RenewCoarse,
    /// Wielandt fallback requested (only legal when full operator storage is available).
    FallbackWielandt,
    /// Terminated with converged residual.
    Converged,
    /// Terminated without convergence or after exhausting step/renewal budgets.
    Failed,
}

/// Verified event fed to [`CmfdController::step`].
#[derive(core::clone::Clone, Copy)]
#[cfg_attr(not(creusot), derive(Debug, core::cmp::PartialEq, core::cmp::Eq))]
pub enum CmfdEvent {
    /// Residual met tolerance.
    Converged,
    /// Cycle stalled and requests coarse-operator renewal.
    RequestRenew,
    /// Cycle requests fallback to full Wielandt solve.
    RequestFallback,
    /// Normal continuation step.
    Continue,
}

// - structures section                                                               - //

/// Finite-budget host-driver controller for CMFD cycle transitions.
///
/// # Examples
///
/// ```
/// use atome_host_audit::{CmfdController, CmfdEvent, CmfdPhase};
///
/// let mut ctrl = CmfdController::new(4, 1, false);
/// ctrl.step(CmfdEvent::RequestRenew);
/// assert_eq!(ctrl.phase, CmfdPhase::RenewCoarse);
/// // Compact storage forbids Wielandt fallback and fails closed instead of panicking.
/// ctrl.step(CmfdEvent::RequestFallback);
/// assert_eq!(ctrl.phase, CmfdPhase::Failed);
/// ```
#[derive(core::clone::Clone, Copy)]
#[cfg_attr(not(creusot), derive(Debug, core::cmp::PartialEq, core::cmp::Eq))]
pub struct CmfdController {
    /// Current phase.
    pub phase: CmfdPhase,
    /// Completed step count.
    pub steps: usize,
    /// Hard upper bound on steps.
    pub max_steps: usize,
    /// Completed coarse renewals.
    pub renewals: usize,
    /// Hard upper bound on coarse renewals.
    pub max_renewals: usize,
    /// Whether the underlying [`WithinGroupStorage`] carries full operator entries.
    pub has_full_storage: bool,
}

/// Verified flat `(lane, group)` indexing helper for batched GPU host marshaling.
///
/// # Examples
///
/// ```
/// use atome_host_audit::BatchedLaneLayout;
///
/// let layout = BatchedLaneLayout::try_new(2, 3).expect("fits in usize");
/// let buf = [10, 20, 30, 40, 50, 60];
/// assert_eq!(layout.offset(1, 2), Some(5));
/// assert_eq!(layout.get_entry(&buf, 1, 2), Some(&60));
/// assert_eq!(layout.offset(2, 0), None);
/// ```
#[derive(core::clone::Clone, Copy)]
#[cfg_attr(not(creusot), derive(Debug, core::cmp::PartialEq, core::cmp::Eq))]
pub struct BatchedLaneLayout {
    /// Number of concurrent resident lanes.
    pub n_lanes: usize,
    /// Number of energy groups per lane.
    pub n_groups: usize,
}

/// Borrow-checked lease replacing raw pointer-address cache keys.
///
/// The lifetime `'t` statically prevents the underlying host cross-section slice from being
/// dropped or reallocated while any batched GPU lane still references this lease.
///
/// # Examples
///
/// ```
/// use atome_host_audit::SharedXsLease;
///
/// let xs = [1.0_f64, 2.0, 3.0];
/// let lease = SharedXsLease::new(&xs, 7);
/// assert!(lease.matches_generation(7));
/// assert_eq!(lease.generation(), 7);
/// assert_eq!(lease.as_slice(), &xs);
/// ```
#[derive(core::clone::Clone, Copy)]
#[cfg_attr(not(creusot), derive(Debug))]
pub struct SharedXsLease<'t, T> {
    /// Borrowed backing cross-section slice pinned by lifetime `'t`.
    data: &'t [T],
    /// Monotonic logical generation identifying the slice contents (never a pointer address).
    generation: u64,
}

// - implementations section                                                          - //

impl<F, C> WithinGroupStorage<F, C> {
    /// Logic predicate: compact view length across both storage modes.
    #[logic(open)]
    pub fn compact_len(&self) -> Int {
        pearlite! {
            match *self {
                Self::Full { ref compact, .. } => compact@.len(),
                Self::SteadyCompact(ref compact) => compact@.len(),
            }
        }
    }

    /// Logic predicate: whether full operator entries are available.
    #[logic(open)]
    pub fn has_full(&self) -> bool {
        pearlite! {
            match *self {
                Self::Full { .. } => true,
                Self::SteadyCompact(_) => false,
            }
        }
    }

    /// Returns `true` iff this operator is stored in compact-only mode.
    #[ensures(result == !self.has_full())]
    #[must_use]
    pub fn is_steady_compact(&self) -> bool {
        matches!(self, Self::SteadyCompact(_))
    }

    /// Returns the number of groups available in compact representation.
    #[ensures(result@ == self.compact_len())]
    #[must_use]
    pub fn compact_groups(&self) -> usize {
        match self {
            Self::Full { compact, .. } | Self::SteadyCompact(compact) => compact.len(),
        }
    }

    /// Checked lookup of the compact operator for energy group `g`.
    #[ensures(match result {
        Some(_) => g@ < self.compact_len(),
        None => g@ >= self.compact_len(),
    })]
    #[must_use]
    pub fn get_compact(&self, g: usize) -> Option<&C> {
        match self {
            Self::Full { compact, .. } | Self::SteadyCompact(compact) => compact.get(g),
        }
    }

    /// Checked lookup of the full operator for energy group `g`.
    /// Always returns `None` in `SteadyCompact` mode — never panics.
    #[ensures(!self.has_full() ==> result == None)]
    #[must_use]
    pub fn get_full(&self, g: usize) -> Option<&F> {
        match self {
            Self::Full { ops, .. } => ops.get(g),
            Self::SteadyCompact(_) => None,
        }
    }
}

impl CmfdController {
    /// Structural invariant maintained across every transition.
    #[logic(open)]
    pub fn inv(&self) -> bool {
        pearlite! {
            self.steps@ <= self.max_steps@
                && self.renewals@ <= self.max_renewals@
                && (self.phase == CmfdPhase::FallbackWielandt ==> self.has_full_storage)
        }
    }

    /// Logic predicate: whether the controller has reached a terminal phase.
    #[logic(open)]
    pub fn is_terminal(&self) -> bool {
        pearlite! {
            match self.phase {
                CmfdPhase::Converged | CmfdPhase::Failed => true,
                CmfdPhase::Active | CmfdPhase::RenewCoarse | CmfdPhase::FallbackWielandt => false,
            }
        }
    }

    /// Creates a new controller in [`CmfdPhase::Active`].
    #[ensures(result.inv())]
    #[ensures(result.steps@ == 0)]
    #[ensures(result.renewals@ == 0)]
    #[ensures(result.phase == CmfdPhase::Active)]
    #[must_use]
    pub fn new(max_steps: usize, max_renewals: usize, has_full_storage: bool) -> Self {
        Self {
            phase: CmfdPhase::Active,
            steps: 0,
            max_steps,
            renewals: 0,
            max_renewals,
            has_full_storage,
        }
    }

    /// Advances the CMFD controller by one event, preserving `Self::inv`.
    ///
    /// * Guarantees `steps` never exceeds `max_steps` and never overflows `usize`.
    /// * Guarantees `renewals` never exceeds `max_renewals`.
    /// * Guarantees strict progress: from any non-terminal state, either `steps` strictly
    ///   increases or the phase becomes terminal (`Failed` when step budget is exhausted).
    /// * Rejects `FallbackWielandt` when `has_full_storage == false`, transitioning cleanly
    ///   to `CmfdPhase::Failed` instead of indexing absent full-operator buffers.
    #[requires((*self).inv())]
    #[ensures((^self).inv())]
    #[ensures((^self).max_steps == (*self).max_steps)]
    #[ensures((^self).max_renewals == (*self).max_renewals)]
    #[ensures((^self).steps@ >= (*self).steps@)]
    #[ensures((^self).renewals@ >= (*self).renewals@)]
    #[ensures((^self).has_full_storage == (*self).has_full_storage)]
    #[ensures((*self).is_terminal() ==> ^self == *self)]
    #[ensures(!(*self).is_terminal() ==> (^self).steps@ > (*self).steps@ || (^self).is_terminal())]
    #[ensures(!(*self).has_full_storage ==> (^self).phase != CmfdPhase::FallbackWielandt)]
    pub fn step(&mut self, event: CmfdEvent) {
        if matches!(self.phase, CmfdPhase::Converged | CmfdPhase::Failed) {
            return;
        }
        if self.steps >= self.max_steps {
            self.phase = CmfdPhase::Failed;
            return;
        }
        self.steps += 1;
        match event {
            CmfdEvent::Converged => {
                self.phase = CmfdPhase::Converged;
            }
            CmfdEvent::RequestRenew => {
                if self.renewals < self.max_renewals {
                    self.renewals += 1;
                    self.phase = CmfdPhase::RenewCoarse;
                } else {
                    self.phase = CmfdPhase::Failed;
                }
            }
            CmfdEvent::RequestFallback => {
                if self.has_full_storage {
                    self.phase = CmfdPhase::FallbackWielandt;
                } else {
                    self.phase = CmfdPhase::Failed;
                }
            }
            CmfdEvent::Continue => {
                self.phase = CmfdPhase::Active;
            }
        }
    }

    /// Feeds a slice of events until termination or slice exhaustion, returning steps consumed.
    #[requires((*self).inv())]
    #[ensures((^self).inv())]
    #[ensures((^self).has_full_storage == (*self).has_full_storage)]
    #[ensures(result@ <= events@.len())]
    #[ensures(!(*self).has_full_storage ==> (^self).phase != CmfdPhase::FallbackWielandt)]
    pub fn run_until_terminal(&mut self, events: &[CmfdEvent]) -> usize {
        #[cfg_attr(
            not(creusot),
            allow(
                unused_variables,
                reason = "Creusot ghost snapshot referenced only in loop invariants"
            )
        )]
        let has_full0: Snapshot<bool> = snapshot! { self.has_full_storage };
        let mut i = 0_usize;
        #[invariant(i@ <= events@.len())]
        #[invariant((*self).inv())]
        #[invariant((*self).has_full_storage == *has_full0)]
        #[variant(events@.len() - i@)]
        while i < events.len() {
            if matches!(self.phase, CmfdPhase::Converged | CmfdPhase::Failed) {
                break;
            }
            if let Some(&ev) = events.get(i) {
                self.step(ev);
            }
            i += 1;
        }
        i
    }

    /// Repeatedly steps with `default_event` until reaching a terminal phase (`Converged` or
    /// `Failed`), formally proving termination within `max_steps - steps + 1` steps.
    #[requires((*self).inv())]
    #[ensures((^self).inv())]
    #[ensures((^self).is_terminal())]
    #[ensures((^self).has_full_storage == (*self).has_full_storage)]
    pub fn drive_to_termination(&mut self, default_event: CmfdEvent) {
        #[cfg_attr(
            not(creusot),
            allow(
                unused_variables,
                reason = "Creusot ghost snapshot referenced only in loop invariants"
            )
        )]
        let has_full0: Snapshot<bool> = snapshot! { self.has_full_storage };
        #[cfg_attr(
            not(creusot),
            allow(
                unused_variables,
                reason = "Creusot ghost snapshot referenced only in loop invariants"
            )
        )]
        let max_steps0: Snapshot<usize> = snapshot! { self.max_steps };
        #[invariant((*self).inv())]
        #[invariant((*self).has_full_storage == *has_full0)]
        #[invariant((*self).max_steps == *max_steps0)]
        #[variant(if (*self).is_terminal() { 0 } else { (*self).max_steps@ - (*self).steps@ + 1 })]
        while !matches!(self.phase, CmfdPhase::Converged | CmfdPhase::Failed) {
            self.step(default_event);
        }
    }
}

impl BatchedLaneLayout {
    /// Checked constructor ensuring `n_lanes * n_groups` fits in `usize`.
    #[ensures(match result {
        Some(layout) => layout.n_lanes == n_lanes
            && layout.n_groups == n_groups
            && layout.n_lanes@ * layout.n_groups@ <= usize::MAX@,
        None => n_lanes@ * n_groups@ > usize::MAX@,
    })]
    #[must_use]
    pub fn try_new(n_lanes: usize, n_groups: usize) -> Option<Self> {
        let _total = n_lanes.checked_mul(n_groups)?;
        Some(Self { n_lanes, n_groups })
    }

    /// Computes flat offset `lane * n_groups + group` with formal bounds and overflow proof.
    #[requires(self.n_lanes@ * self.n_groups@ <= usize::MAX@)]
    #[ensures(match result {
        Some(off) => lane@ < self.n_lanes@
            && group@ < self.n_groups@
            && off@ == lane@ * self.n_groups@ + group@
            && off@ < self.n_lanes@ * self.n_groups@,
        None => lane@ >= self.n_lanes@ || group@ >= self.n_groups@,
    })]
    #[must_use]
    pub fn offset(&self, lane: usize, group: usize) -> Option<usize> {
        if lane >= self.n_lanes || group >= self.n_groups {
            return None;
        }
        let base = lane.checked_mul(self.n_groups)?;
        base.checked_add(group)
    }

    /// Bounds-checked slice fetch at `(lane, group)`.
    #[requires(self.n_lanes@ * self.n_groups@ <= usize::MAX@)]
    #[ensures(match result {
        Some(_) => lane@ < self.n_lanes@ && group@ < self.n_groups@
            && lane@ * self.n_groups@ + group@ < buf@.len(),
        None => lane@ >= self.n_lanes@ || group@ >= self.n_groups@
            || lane@ * self.n_groups@ + group@ >= buf@.len(),
    })]
    #[must_use]
    pub fn get_entry<'a, T>(
        &self,
        buf: &'a [T],
        lane: usize,
        group: usize,
    ) -> Option<&'a T> {
        let off = self.offset(lane, group)?;
        buf.get(off)
    }
}

impl<'t, T> SharedXsLease<'t, T> {
    /// Creates a new lifetime-bound lease over `data` tagged with a logical `generation`.
    #[ensures(result.generation == generation)]
    #[must_use]
    pub fn new(data: &'t [T], generation: u64) -> Self {
        Self { data, generation }
    }

    /// Logical content/version identifier (monotonic generation, never a memory address).
    #[ensures(result == self.generation)]
    #[must_use]
    pub fn generation(&self) -> u64 {
        self.generation
    }

    /// Returns the borrowed backing slice.
    #[must_use]
    pub fn as_slice(&self) -> &'t [T] {
        self.data
    }

    /// Returns `true` iff `self` matches the requested logical generation.
    #[ensures(result == (self.generation == expected_gen))]
    #[must_use]
    pub fn matches_generation(&self, expected_gen: u64) -> bool {
        self.generation == expected_gen
    }
}

// - witness section                                                                  - //

mod witness {
    #[cfg(creusot)]
    use creusot_std::invariant::Invariant;
    use creusot_std::prelude::*;

    /// Encapsulated witness guaranteeing a grid slice contains at least two knots
    /// (at least one lookup interval).
    ///
    /// Keeping `grid` private inside `mod witness` prevents sibling functions in the
    /// parent module from forging or mutating the validated length invariant directly.
    #[derive(core::clone::Clone, Copy)]
    #[cfg_attr(not(creusot), derive(Debug))]
    pub struct ValidatedGrid<'a> {
        /// Private backing knot slice guaranteed to have length `>= 2`.
        grid: &'a [f64],
    }

    #[cfg(creusot)]
    impl Invariant for ValidatedGrid<'_> {
        #[logic(open(self))]
        fn invariant(self) -> bool {
            pearlite! { self.grid@.len() >= 2 }
        }
    }

    #[cfg(creusot)]
    impl View for ValidatedGrid<'_> {
        type ViewTy = Seq<f64>;

        #[logic(open(self))]
        fn view(self) -> Seq<f64> {
            pearlite! { self.grid@ }
        }
    }

    impl<'a> ValidatedGrid<'a> {
        /// Constructs a [`ValidatedGrid`] witness if `grid.len() >= 2`, else returns `None`.
        #[ensures(match result {
            Some(g) => g@ == grid@ && grid@.len() >= 2,
            None => grid@.len() < 2,
        })]
        #[must_use]
        pub fn new(grid: &'a [f64]) -> Option<Self> {
            if grid.len() >= 2 {
                Some(Self { grid })
            } else {
                None
            }
        }

        /// Returns the validated backing slice.
        #[ensures(result@ == self@ && result@.len() >= 2)]
        #[must_use]
        pub fn as_slice(&self) -> &'a [f64] {
            self.grid
        }

        /// Returns the number of grid knots (always `>= 2`).
        #[ensures(result@ == self@.len() && result@ >= 2)]
        #[must_use]
        pub fn len(&self) -> usize {
            self.grid.len()
        }

        /// Always returns `false` because a [`ValidatedGrid`] holds at least two knots.
        #[ensures(!result)]
        #[must_use]
        pub fn is_empty(&self) -> bool {
            false
        }

        /// Returns the number of intervals `len() - 1` (always `>= 1`).
        #[ensures(result@ == self@.len() - 1 && result@ >= 1)]
        #[must_use]
        pub fn n_intervals(&self) -> usize {
            self.grid.len() - 1
        }

        /// Bounds-checked fetch of interval `(grid[idx], grid[idx + 1])`.
        #[ensures(match result {
            Some(_) => idx@ + 1 < self@.len(),
            None => idx@ + 1 >= self@.len(),
        })]
        #[must_use]
        pub fn get_interval(&self, idx: usize) -> Option<(f64, f64)> {
            let &lo = self.grid.get(idx)?;
            let next = idx.checked_add(1)?;
            let &hi = self.grid.get(next)?;
            Some((lo, hi))
        }
    }
}

pub use witness::ValidatedGrid;

// - traits section                                                                   - //

/// Zero-`#[trusted]` opaque floating-point leaf contract for verified grid lookups.
///
/// Creusot treats these methods as unconstrained leaves so the integer clamping,
/// fail-closed non-finite guard, and interval indexing are proved universally without
/// hiding control flow behind `#[cfg(not(creusot))]` or trusting bounds promises.
pub trait FloatLookupOps {
    /// Opaque runtime finiteness guard (fail-closed on `NaN` or infinity).
    fn is_finite(x: f64) -> bool;
    /// Opaque float-to-bin index proposal (clamped in safe Rust before indexing).
    fn float_to_bin(x: f64, origin: f64, inv_step: f64) -> usize;
}

/// Zero-sized runtime implementor of [`FloatLookupOps`] using native IEEE-754 `f64`.
#[cfg(not(creusot))]
pub struct NativeFloatLookup;

#[cfg(not(creusot))]
#[allow(
    clippy::inline_always,
    reason = "ZST trait leaf wrapper must inline away to match bare f64 lookup codegen"
)]
impl FloatLookupOps for NativeFloatLookup {
    #[inline(always)]
    fn is_finite(x: f64) -> bool {
        x.is_finite()
    }

    #[inline(always)]
    #[allow(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "saturating float-to-usize proposal is clamped immediately in safe Rust"
    )]
    fn float_to_bin(x: f64, origin: f64, inv_step: f64) -> usize {
        ((x - origin) * inv_step).floor() as usize
    }
}

// - functions section                                                                - //

/// Computes a safe, clamped interval index for `x` against a [`ValidatedGrid`].
///
/// Fails closed with `None` if any floating-point input is non-finite. The proposed
/// index from [`FloatLookupOps::float_to_bin`] is unconstrained to Creusot and clamped
/// immediately via a verified integer guard so `k < grid.len() - 1` holds unconditionally.
#[ensures(match result {
    Some(k) => k@ + 1 < grid@.len(),
    None => true,
})]
#[must_use]
pub fn lookup_interval_clamped<O: FloatLookupOps>(
    grid: ValidatedGrid<'_>,
    x: f64,
    origin: f64,
    inv_step: f64,
) -> Option<usize> {
    if !O::is_finite(x) || !O::is_finite(origin) || !O::is_finite(inv_step) {
        return None;
    }
    let raw = O::float_to_bin(x, origin, inv_step);
    let max_bin = grid.n_intervals() - 1;
    Some(if raw < max_bin { raw } else { max_bin })
}

/// Fetches `(idx, grid[idx], grid[idx + 1])` via [`lookup_interval_clamped`] and
/// [`ValidatedGrid::get_interval`], proving in-bounds access for all traces.
#[ensures(match result {
    Some((k, _, _)) => k@ + 1 < grid@.len(),
    None => true,
})]
#[must_use]
pub fn fetch_interval_clamped<O: FloatLookupOps>(
    grid: ValidatedGrid<'_>,
    x: f64,
    origin: f64,
    inv_step: f64,
) -> Option<(usize, f64, f64)> {
    let idx = lookup_interval_clamped::<O>(grid, x, origin, inv_step)?;
    let (lo, hi) = grid.get_interval(idx)?;
    Some((idx, lo, hi))
}

/// Runtime IEEE-754 `f64` convenience wrapper over [`fetch_interval_clamped`].
///
/// # Examples
///
/// ```
/// use atome_host_audit::{ValidatedGrid, lookup_interval_f64};
///
/// let knots = [0.0_f64, 1.0, 2.0, 3.0];
/// let grid = ValidatedGrid::new(&knots).expect("at least 2 knots");
/// assert_eq!(lookup_interval_f64(grid, 1.25, 0.0, 1.0), Some((1, 1.0, 2.0)));
/// assert_eq!(lookup_interval_f64(grid, -5.0, 0.0, 1.0), Some((0, 0.0, 1.0)));
/// assert_eq!(lookup_interval_f64(grid, 99.0, 0.0, 1.0), Some((2, 2.0, 3.0)));
/// assert_eq!(lookup_interval_f64(grid, f64::NAN, 0.0, 1.0), None);
/// ```
#[cfg(not(creusot))]
#[must_use]
pub fn lookup_interval_f64(
    grid: ValidatedGrid<'_>,
    x: f64,
    origin: f64,
    inv_step: f64,
) -> Option<(usize, f64, f64)> {
    fetch_interval_clamped::<NativeFloatLookup>(grid, x, origin, inv_step)
}

/// Counts active lanes inside a host mask slice without panicking or overflowing.
///
/// # Examples
///
/// ```
/// use atome_host_audit::count_active_lanes;
///
/// assert_eq!(count_active_lanes(&[true, false, true, true]), 3);
/// assert_eq!(count_active_lanes(&[]), 0);
/// ```
#[ensures(result@ <= mask@.len())]
#[must_use]
pub fn count_active_lanes(mask: &[bool]) -> usize {
    let mut active = 0_usize;
    let mut i = 0_usize;
    #[invariant(i@ <= mask@.len())]
    #[invariant(active@ <= i@)]
    #[variant(mask@.len() - i@)]
    while i < mask.len() {
        if let Some(&is_on) = mask.get(i)
            && is_on
        {
            active += 1;
        }
        i += 1;
    }
    active
}

// ------------------------------------------------------------------------------------ //
// - tests section                                                                    - //
// ------------------------------------------------------------------------------------ //

#[cfg(all(test, not(creusot)))]
mod tests {
    use super::*;
    use std::vec;

    /// Checks compact vs full lookups and confirms `get_full` returns `None` in compact mode.
    #[test]
    fn within_group_storage_distinguishes_modes() {
        let compact: WithinGroupStorage<u32, u32> =
            WithinGroupStorage::SteadyCompact(vec![10, 20, 30]);
        assert!(compact.is_steady_compact());
        assert_eq!(compact.compact_groups(), 3);
        assert_eq!(compact.get_compact(1), Some(&20));
        assert_eq!(compact.get_compact(3), None);
        assert_eq!(compact.get_full(0), None);

        let full = WithinGroupStorage::Full {
            ops: vec![1, 2],
            compact: vec![10, 20],
        };
        assert!(!full.is_steady_compact());
        assert_eq!(full.get_full(1), Some(&2));
        assert_eq!(full.get_full(2), None);
        assert_eq!(full.get_compact(0), Some(&10));
    }

    /// Confirms fallback from compact mode transitions cleanly to `Failed` and stays there.
    #[test]
    fn cmfd_controller_forbids_compact_fallback_and_terminates() {
        let mut c = CmfdController::new(3, 1, false);
        c.step(CmfdEvent::RequestRenew);
        assert_eq!(c.phase, CmfdPhase::RenewCoarse);
        assert_eq!(c.renewals, 1);

        c.step(CmfdEvent::RequestFallback);
        assert_eq!(c.phase, CmfdPhase::Failed);
        assert_eq!(c.steps, 2);

        // Terminal state is absorbing.
        c.step(CmfdEvent::Continue);
        assert_eq!(c.phase, CmfdPhase::Failed);
        assert_eq!(c.steps, 2);
    }

    /// Confirms both `max_renewals` and `max_steps` fail closed when exhausted.
    #[test]
    fn cmfd_controller_enforces_step_and_renewal_budgets() {
        let mut c = CmfdController::new(2, 1, true);
        c.step(CmfdEvent::RequestRenew);
        assert_eq!(c.phase, CmfdPhase::RenewCoarse);
        c.step(CmfdEvent::RequestRenew);
        assert_eq!(c.phase, CmfdPhase::Failed);
        assert_eq!(c.renewals, 1);

        let mut c2 = CmfdController::new(1, 5, true);
        c2.step(CmfdEvent::RequestFallback);
        assert_eq!(c2.phase, CmfdPhase::FallbackWielandt);
        c2.step(CmfdEvent::Continue);
        assert_eq!(c2.phase, CmfdPhase::Failed);
        assert_eq!(c2.steps, 1);
    }

    /// Confirms checked flat `(lane, group)` offsets, OOB rejection, and active-lane counts.
    #[test]
    fn batched_lane_layout_and_active_count() {
        let layout = BatchedLaneLayout::try_new(4, 3).unwrap_or(BatchedLaneLayout {
            n_lanes: 0,
            n_groups: 0,
        });
        let data = [0_u32, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
        assert_eq!(layout.offset(2, 1), Some(7));
        assert_eq!(layout.get_entry(&data, 2, 1), Some(&7));
        assert_eq!(layout.offset(4, 0), None);
        assert_eq!(layout.offset(0, 3), None);
        assert_eq!(layout.get_entry(&data[..5], 2, 0), None);
        assert_eq!(count_active_lanes(&[true, false, true, true]), 3);
        assert_eq!(count_active_lanes(&[]), 0);
    }

    /// Confirms cache-key equality tracks logical generation rather than slice address.
    #[test]
    fn shared_xs_lease_uses_logical_generation() {
        let buf = vec![1.0_f64, 2.0, 3.0];
        let lease = SharedXsLease::new(&buf, 42);
        assert!(lease.matches_generation(42));
        assert!(!lease.matches_generation(43));
        assert_eq!(lease.generation(), 42);
        assert_eq!(lease.as_slice().len(), 3);
    }

    /// Confirms `ValidatedGrid` rejects short slices, clamps out-of-range finite inputs,
    /// and fails closed on `NaN` and infinities.
    #[test]
    fn validated_grid_lookup_clamps_and_fails_closed() {
        assert!(ValidatedGrid::new(&[]).is_none());
        assert!(ValidatedGrid::new(&[1.0]).is_none());

        let knots = [0.0_f64, 1.0, 2.0, 3.0];
        let Some(grid) = ValidatedGrid::new(&knots) else {
            assert!(
                ValidatedGrid::new(&knots).is_some(),
                "4-knot grid must be valid"
            );
            return;
        };
        assert_eq!(grid.len(), 4);
        assert!(!grid.is_empty());
        assert_eq!(grid.n_intervals(), 3);
        assert_eq!(grid.as_slice(), &knots);
        assert_eq!(grid.get_interval(3), None);

        assert_eq!(
            lookup_interval_f64(grid, -10.0, 0.0, 1.0),
            Some((0, 0.0, 1.0))
        );
        assert_eq!(
            lookup_interval_f64(grid, 0.5, 0.0, 1.0),
            Some((0, 0.0, 1.0))
        );
        assert_eq!(
            lookup_interval_f64(grid, 1.9, 0.0, 1.0),
            Some((1, 1.0, 2.0))
        );
        assert_eq!(
            lookup_interval_f64(grid, 2.1, 0.0, 1.0),
            Some((2, 2.0, 3.0))
        );
        assert_eq!(
            lookup_interval_f64(grid, 50.0, 0.0, 1.0),
            Some((2, 2.0, 3.0))
        );
        assert_eq!(lookup_interval_f64(grid, f64::NAN, 0.0, 1.0), None);
        assert_eq!(lookup_interval_f64(grid, f64::INFINITY, 0.0, 1.0), None);
        assert_eq!(lookup_interval_f64(grid, f64::NEG_INFINITY, 0.0, 1.0), None);
        assert_eq!(lookup_interval_f64(grid, 1.0, f64::NAN, 1.0), None);
        assert_eq!(lookup_interval_f64(grid, 1.0, 0.0, f64::INFINITY), None);
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    /// Bounded symbolic proof that `CmfdController` respects budgets, forbids compact
    /// fallback, and always terminates within `max_steps + 1` steps.
    #[kani::proof]
    fn check_cmfd_cycle_terminates() {
        let max_steps: usize = kani::any();
        let max_renewals: usize = kani::any();
        let has_full: bool = kani::any();
        kani::assume(max_steps <= 6);
        kani::assume(max_renewals <= 4);
        let mut ctrl = CmfdController::new(max_steps, max_renewals, has_full);
        let mut saw_fallback = false;
        for i in 0..7_usize {
            if i > max_steps {
                break;
            }
            let ev_idx: u8 = kani::any();
            let ev = match ev_idx % 4 {
                0 => CmfdEvent::Converged,
                1 => CmfdEvent::RequestRenew,
                2 => CmfdEvent::RequestFallback,
                _ => CmfdEvent::Continue,
            };
            ctrl.step(ev);
            kani::assert(ctrl.steps <= ctrl.max_steps, "steps within budget");
            kani::assert(ctrl.renewals <= ctrl.max_renewals, "renewals within budget");
            if !has_full {
                kani::assert(
                    ctrl.phase != CmfdPhase::FallbackWielandt,
                    "compact storage cannot enter full fallback",
                );
            } else if ctrl.phase == CmfdPhase::FallbackWielandt {
                saw_fallback = true;
            }
        }
        kani::assert(
            ctrl.phase == CmfdPhase::Converged || ctrl.phase == CmfdPhase::Failed,
            "cycle must reach terminal phase within max_steps + 1 steps",
        );
        kani::cover!(ctrl.phase == CmfdPhase::Failed);
        kani::cover!(ctrl.phase == CmfdPhase::Converged);
        kani::cover!(saw_fallback);
    }

    /// Bounded symbolic proof that `BatchedLaneLayout::offset` stays in bounds or returns `None`.
    #[kani::proof]
    fn check_batched_lane_offset_bounds() {
        let n_lanes: usize = kani::any();
        let n_groups: usize = kani::any();
        let lane: usize = kani::any();
        let group: usize = kani::any();
        kani::assume(n_lanes <= 128 && n_groups <= 128);
        if let Some(layout) = BatchedLaneLayout::try_new(n_lanes, n_groups) {
            if let Some(off) = layout.offset(lane, group) {
                kani::assert(lane < n_lanes && group < n_groups, "valid coords");
                kani::assert(off < n_lanes * n_groups, "offset in bounds");
                kani::cover!(off > 0);
            } else {
                kani::assert(lane >= n_lanes || group >= n_groups, "oob rejected");
            }
        }
    }

    /// Bounded symbolic proof that compact `WithinGroupStorage` lookups never panic for any `g`.
    #[kani::proof]
    fn check_within_group_storage_no_panic() {
        let g: usize = kani::any();
        let compact: WithinGroupStorage<u32, u32> =
            WithinGroupStorage::SteadyCompact(std::vec![7, 11]);
        kani::assert(compact.get_full(g).is_none(), "no full entry in compact");
        if let Some(&v) = compact.get_compact(g) {
            kani::assert(g < 2 && (v == 7 || v == 11), "checked compact read");
            kani::cover!(v == 11);
        } else {
            kani::assert(g >= 2, "oob compact returns None");
        }
    }

    /// Bounded symbolic proof that `lookup_interval_f64` fails closed on non-finite `x`
    /// and always returns an in-bounds interval `(grid[idx], grid[idx + 1])` when finite.
    #[kani::proof]
    fn check_validated_grid_lookup_f64() {
        let knots = [0.0_f64, 1.0, 2.0, 3.0];
        let Some(grid) = ValidatedGrid::new(&knots) else {
            kani::assert(false, "4-knot grid must be valid");
            return;
        };
        let x: f64 = kani::any();
        let got = lookup_interval_f64(grid, x, 0.0, 1.0);
        if !x.is_finite() {
            kani::assert(got.is_none(), "non-finite x must fail closed");
            kani::cover!(got.is_none());
        } else if let Some((idx, lo, hi)) = got {
            kani::assert(idx + 1 < 4, "interval index strictly in bounds");
            let want_lo = knots.get(idx).copied().unwrap_or(f64::NAN);
            let want_hi = knots.get(idx + 1).copied().unwrap_or(f64::NAN);
            kani::assert(lo.to_bits() == want_lo.to_bits(), "exact lower knot");
            kani::assert(hi.to_bits() == want_hi.to_bits(), "exact upper knot");
            kani::cover!(idx == 0);
            kani::cover!(idx == 1);
            kani::cover!(idx == 2);
        } else {
            kani::assert(false, "finite x on valid grid must return interval");
        }
    }
}

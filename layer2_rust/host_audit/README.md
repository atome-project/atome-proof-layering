# Host Controller Typestate & Panic Freedom (`atome-host-audit`)

Proves five structural panic-freedom, witness-encapsulation, and typestate properties in Creusot and Kani.

- **`#![deny(clippy::indexing_slicing)]`**, `unsafe_code = "forbid"`, zero `unwrap`/`expect`/`panic!` in non-test code, zero `#[trusted]`.
- **Verified components (`src/lib.rs`):**
  1. `WithinGroupStorage<F, C>` (`Full { ops, compact }` vs `SteadyCompact(compact)`): eliminates empty-`Vec` sentinels.
  2. `CmfdController`: monotone step counter, bounded renewals, budget-preserving `step` postconditions, verified `run_until_terminal` and `drive_to_termination` (`#[ensures((^self).is_terminal())]` via decreasing `#[variant]`), and rejects compact-mode `FallbackWielandt`.
  3. `BatchedLaneLayout` + `count_active_lanes`: overflow-checked `lane * n_groups + group` offset and checked slice lookups.
  4. `SharedXsLease<'t, T>`: lifetime-bound cache sharing replacing raw pointer-address keys.
  5. `ValidatedGrid<'a>` (`mod witness`, private `grid` field inaccessible to sibling functions) + zero-`#[trusted]` opaque `FloatLookupOps` + Creusot-verified `lookup_interval_clamped` / `fetch_interval_clamped` + ZST `#[inline(always)]` `NativeFloatLookup` (`lookup_interval_f64`): proves fail-closed non-finite handling and unconditional in-bounds interval indexing across all execution traces.
- **Checks:** `6/6` unit tests + `6/6` doc-tests, **`34` Creusot proof files** (`0` unproved goals), **`4` Kani harnesses** (`check_cmfd_cycle_terminates`, `check_batched_lane_offset_bounds`, `check_within_group_storage_no_panic`, `check_validated_grid_lookup_f64`).

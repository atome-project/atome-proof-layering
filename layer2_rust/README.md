# Layer 2 — Deductive Rust Verification & Bounded Checking

Cargo workspace verifying the Rust control-flow, memory-safety, and SIMD congruence components of **`atome-proof-layering`**.

| Crate | Scope | Verification |
| :--- | :--- | :--- |
| [`host_audit/`](host_audit/README.md) (`atome-host-audit`) | Exhaustive `WithinGroupStorage`, terminating `CmfdController`, overflow-checked `BatchedLaneLayout`, lifetime-bound `SharedXsLease` (`unsafe_code = "forbid"`, `clippy::indexing_slicing = "deny"`) | `Creusot 0.16` (`24` files) + `Kani` (`3`) + `5/5` tests |
| [`simd_lane/`](simd_lane/README.md) (`atome-simd-lane`) | Opaque-FP `Lane` trait equivalence over arbitrary `n` (`0`, `< W`, `k*W`, `k*W+r`); `load`/`store` proved in Creusot; TCB confined to `2` leaf implementations (**`10`** `#[trusted]` FP methods, 5 per leaf) | `Creusot 0.16` (`34` files) + `Kani` (`1`) + `2/2` silicon tests |

Combined workspace replay: **`58` proved Creusot files, `0` unproved goals, `4/4` Kani harnesses, `7/7` unit tests.** `rust-toolchain.toml` pins `nightly-2026-10-26` to match `creusot-std 0.16`.

## Run Locally

```bash
make layer2
# Runs cargo test, cargo clippy --all-targets -- -D warnings, cargo creusot --replay, and cargo kani
```

See [`../doc/TESTING-AND-PROMOTION.md`](../doc/TESTING-AND-PROMOTION.md) for verification gates and audit status.

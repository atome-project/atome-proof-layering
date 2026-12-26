# Layer 2 — Deductive Rust Verification & Bounded Checking

Cargo workspace verifying the Rust control-flow, memory-safety, and SIMD congruence components of **`atome-proof-layering`**.

| Crate | Scope | Verification |
| :--- | :--- | :--- |
| [`host_audit/`](host_audit/README.md) (`atome-host-audit`) | Exhaustive `WithinGroupStorage`, terminating `CmfdController`, overflow-checked `BatchedLaneLayout`, lifetime-bound `SharedXsLease`, `mod witness` `ValidatedGrid` + zero-`#[trusted]` `FloatLookupOps` (`unsafe_code = "forbid"`, `clippy::indexing_slicing = "deny"`) | `Creusot 0.16` (`34` files) + `Kani` (`4`) + `6/6` unit + **`6/6`** doc-tests |
| [`simd_lane/`](simd_lane/README.md) (`atome-simd-lane`) | Opaque-FP `Lane` trait equivalence over arbitrary `n` (`0`, `< W`, `k*W`, `k*W+r`); `load`/`store` proved in Creusot; `0` `unsafe`; TCB confined to `2` leaf implementations (**`10`** `#[trusted]` FP methods, 5 per leaf) | `Creusot 0.16` (`34` files) + `Kani` (`3`) + `2/2` unit + **`4/4`** doc-tests |
| [`simd_arch/`](simd_arch/README.md) (`atome-simd-arch`) | Isolated hardware `Lane` leaf backends (`Neon2Lane` `aarch64`, `Avx2Lane` `x86_64` `avx2+fma`); excluded from Creusot (`default-members`); **`16`** `unsafe {` blocks (locked), **`0`** `#[trusted]` | Silicon `to_bits()` (`1/1` unit test on host arch) |

Combined workspace replay: **`68` proved Creusot files (`34 + 34`), `0` unproved goals, `7/7` Kani harnesses (`4 + 3`), `9/9` unit tests, `10/10` doc-tests, `16` locked `unsafe {` blocks (`simd_arch` only), `10` locked `#[trusted]` FP methods (`simd_lane` only).** `rust-toolchain.toml` pins `nightly-2026-10-26` to match `creusot-std 0.16`.

## Run Locally

```bash
make layer2
# Runs cargo test, cargo clippy --all-targets -- -D warnings, cargo creusot --replay, and cargo kani
make check-trusted
# Verifies #[trusted] (simd_lane=10, others=0) and unsafe { (simd_arch=16, others=0) locks
make doc-check
# Builds rustdoc with -D warnings and executes all doc-tests
```

See [`../doc/TESTING-AND-PROMOTION.md`](../doc/TESTING-AND-PROMOTION.md) for verification gates and audit status.

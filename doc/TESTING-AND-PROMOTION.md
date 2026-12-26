# Verification Gates & Audit Status

This document defines the six verification gates applied to **`atome-proof-layering`** and records what is currently **verified** versus **pending hardware execution**.

---

## 1. Verification Tiers

| Tier | Applies To | Required Gates | Execution |
| :--- | :--- | :--- | :--- |
| **Tier A (Foundational Proofs & Docs)** | `rocq/theories/*.v`, `doc/TCB-BOUNDARIES.md`, `doc/BRIDGE-MAP.md` | Gate 1 + Gate 5 | Local `make` + CI (`rocq-replay`, `fast-checks`, `opgraph-and-export`) |
| **Tier B (Rust Verification)** | `layer2_rust/host_audit/`, `layer2_rust/simd_lane/`, `layer2_rust/simd_arch/` | Gates 1, 2, 4, 5, 6 | Local `make layer2 && make check-trusted` + CI (`fast-checks`, `kani-verify`, `creusot-replay`) |
| **Tier C (CUDA / NVRTC Kernels)** | `opgraph/` and NVRTC flag hardening (`opgraph/NVRTC_FLAGS.md`) | All 6 gates + live-GPU sanitizer & timing delta | Local `make opgraph` + CI (`opgraph-and-export`) + live GPU run |

---

## 2. Six Verification Gates (Live Status)

- [x] **Gate 1 — Zero Unapproved Axioms, Locked Dependencies & Fresh Bridge Map:**
  - Verified by `make rocq && make check-rocq-switch && make check-axioms-strict && make check-assumptions && make export-mox-k-check && make export-opgraph-flocq-check && make check-bridge-map`.
  - Status: **`9` Rocq files, `214 Qed.`, `0 Admitted`**, **`10/10`** pinned `opam` packages, **`60/60`** headline theorems audited (`9` closed, `45` stdlib-classical, `6` stdlib-classical + kernel primitives), both SHA-256 certificate/AST checks passing, and **`60/60`** bijection in [`BRIDGE-MAP.md`](BRIDGE-MAP.md).
- [x] **Gate 2 — Layer 2 Regression, Deductive Replay & Bounded Model Checking:**
  - Verified by `make layer2`.
  - Status: **`9/9`** unit tests (`6` `host_audit` + `2` `simd_lane` + `1` `simd_arch`), `clippy --all-targets -- -D warnings` clean, **`68/68`** Creusot/Why3 proof files replayed (`34` `host_audit` + `34` `simd_lane`), and **`7/7`** Kani harnesses verified (`4` `host_audit` + `3` `simd_lane`).
- **Gate 3 — Symbolic Host Equivalence & Live-GPU Validation:**
  - [x] **CPU-host symbolic DAG & branch-trace equivalence (`make opgraph`):** `5` lib unit + `1` bin unit + `6` integration tests passing (`cram16_batched.cu`, `cram16_branches` full-branch trace parity, `cmfd_resident.cu`, `40` CTA arrival schedules via reusable `CtaPool`, and `7/7` negative mutations/trace-divergence tests caught).
  - [ ] **Live-GPU execution (`compute-sanitizer` & hardware timing delta):** *Not executed in this standalone repository* (no GPU attached). Follow the validation protocol in [`opgraph/NVRTC_FLAGS.md`](../opgraph/NVRTC_FLAGS.md) whenever tightening NVRTC flags on hardware.
- [x] **Gate 4 — Formatting, Warning-Free Builds, Rustdoc & `unsafe` / `#[trusted]` Discipline:**
  - Verified by `make fmt-check && make check-trusted && make doc-check`.
  - Status: `rustfmt`, `clang-format`, SPDX headers, 90/79/80-col banners, warning-free builds and `rustdoc` (`-D warnings` across `layer2_rust`, `opgraph`, `scripts/export_mox_k` + `16` passing doc-tests), **`16` locked `unsafe {` blocks** (`layer2_rust/simd_arch/src/lib.rs` only, `0` elsewhere), and **`#[trusted]` count locked at `10`** (`layer2_rust/simd_lane/src/lib.rs` only, `0` elsewhere).
- [x] **Gate 5 — Honest TCB, Hypotheses & Caveat Alignment:**
  - Status: Every trust assumption, dynamic-range hypothesis, concrete-branch limitation, unverified `opgraph` emitter boundary, and probabilistic caveat is documented consistently in [`TCB-BOUNDARIES.md`](TCB-BOUNDARIES.md) and [`BRIDGE-MAP.md`](BRIDGE-MAP.md).
- [x] **Gate 6 — Standalone Packaging & CI Gate:**
  - Status: Zero external repository dependencies; all targets pass under `make check-all`. `.github/workflows/ci.yml` wires `fast-checks` (including `check-trusted` and `doc-check`), `rocq-replay`, `opgraph-and-export` (including `export-opgraph-flocq-check`), `kani-verify`, and `creusot-replay` (`ghcr.io/atome-project/creusot-why3:0.16`, replaying all `68` Creusot/Why3 files in `layer2_rust/`) into one required check (`ci-gate`).
  - *Note:* Live GitHub Actions execution of `creusot-replay` awaits initial public publish of `ghcr.io/atome-project/creusot-why3:0.16`; local replay passes via `make layer2`.

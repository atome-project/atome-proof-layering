# Verification Gates & Audit Status

This document defines the six verification gates applied to **`atome-proof-layering`** and records what is currently **verified** versus **pending hardware execution**.

---

## 1. Verification Tiers

| Tier | Applies To | Required Gates | Execution |
| :--- | :--- | :--- | :--- |
| **Tier A (Foundational Proofs & Docs)** | `rocq/theories/*.v`, `doc/TCB-BOUNDARIES.md`, `doc/BRIDGE-MAP.md` | Gate 1 + Gate 5 | Local `make` + CI (`rocq-replay`, `fast-checks`, `opgraph-and-export`) |
| **Tier B (Rust Verification)** | `layer2_rust/host_audit/`, `layer2_rust/simd_lane/` | Gates 1, 2, 4, 5, 6 | Local `make layer2` + CI (`fast-checks`, `kani-verify`) |
| **Tier C (CUDA / NVRTC Kernels)** | `opgraph/` and NVRTC flag hardening (`opgraph/NVRTC_FLAGS.md`) | All 6 gates + live-GPU sanitizer & timing delta | Local `make opgraph` + CI (`opgraph-and-export`) + live GPU run |

---

## 2. Six Verification Gates (Live Status)

- [x] **Gate 1 — Zero Unapproved Axioms, Locked Dependencies & Fresh Bridge Map:**
  - Verified by `make rocq && make check-rocq-switch && make check-axioms-strict && make check-assumptions && make export-mox-k-check && make check-bridge-map`.
  - Status: **`8` Rocq files, `207 Qed.`, `0 Admitted`**, **`10/10`** pinned `opam` packages, **`54/54`** headline theorems audited (`8` closed, `40` stdlib-classical, `6` stdlib-classical + kernel primitives), SHA-256 certificate check passing, and **`54/54`** bijection in [`BRIDGE-MAP.md`](BRIDGE-MAP.md).
- [x] **Gate 2 — Layer 2 Regression, Deductive Replay & Bounded Model Checking:**
  - Verified by `make layer2`.
  - Status: **`7/7`** unit tests, `clippy --all-targets -- -D warnings` clean, **`58/58`** Creusot/Why3 proof files replayed (`24` `host_audit` + `34` `simd_lane`), and **`4/4`** Kani harnesses verified.
- **Gate 3 — Symbolic Host Equivalence & Live-GPU Validation:**
  - [x] **CPU-host symbolic DAG & branch-trace equivalence (`make opgraph`):** `3` unit + `6` integration tests passing (`cram16_batched.cu`, `cram16_branches` full-branch trace parity, `cmfd_resident.cu`, `40` CTA arrival schedules, and `7/7` negative mutations/trace-divergence tests caught).
  - [ ] **Live-GPU execution (`compute-sanitizer` & hardware timing delta):** *Not executed in this standalone repository* (no GPU attached). Follow the validation protocol in [`opgraph/NVRTC_FLAGS.md`](../opgraph/NVRTC_FLAGS.md) whenever tightening NVRTC flags on hardware.
- [x] **Gate 4 — Formatting, Warning-Free Builds & `unsafe` / `#[trusted]` Discipline:**
  - Verified by `make fmt-check`.
  - Status: `rustfmt`, `clang-format`, SPDX headers, warning-free builds, **`0` `unsafe` blocks**, and **`#[trusted]` count locked at `10`** (2 leaf implementations in `layer2_rust/simd_lane/`).
- [x] **Gate 5 — Honest TCB, Hypotheses & Caveat Alignment:**
  - Status: Every trust assumption, dynamic-range hypothesis, concrete-branch limitation, and probabilistic caveat is documented consistently in [`TCB-BOUNDARIES.md`](TCB-BOUNDARIES.md) and [`BRIDGE-MAP.md`](BRIDGE-MAP.md).
- [x] **Gate 6 — Standalone Packaging & CI Gate:**
  - Status: Zero external repository dependencies; all targets pass under `make check-all`. `.github/workflows/ci.yml` runs `fast-checks`, `rocq-replay`, `opgraph-and-export`, and `kani-verify` into one required check (`ci-gate`).
  - *Note:* `cargo creusot --replay` currently runs locally via `make layer2` (pending a reusable Creusot/Why3 CI container image).

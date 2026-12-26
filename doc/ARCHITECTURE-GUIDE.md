# Architecture Guide — `atome-proof-layering`

This guide gives a visual walkthrough of how **`atome-proof-layering`** is structured: how its three verification layers (`rocq/`, `layer2_rust/`, `opgraph/`) fit together, what each tool proves or checks, how audit scripts and CI enforce invariants, and where the residual Trusted Computing Base (TCB) sits.

For the benchmark problem statement, see [`PROBLEM.md`](PROBLEM.md). For reference tables and exact theorem lists, see [`OVERVIEW.md`](OVERVIEW.md), [`PROOF-LAYERS.md`](PROOF-LAYERS.md), [`BRIDGE-MAP.md`](BRIDGE-MAP.md), [`TCB-BOUNDARIES.md`](TCB-BOUNDARIES.md), and [`TESTING-AND-PROMOTION.md`](TESTING-AND-PROMOTION.md).

---

## 1. Repository Verification Stack

No single verifier handles dependent IEEE-754 error analysis, Rust borrow semantics, and CUDA shared-memory kernels at once. Inside `atome-proof-layering`, obligations are split into three complementary layers whose outputs converge on a machine-checked seam (`doc/BRIDGE-MAP.md`):

<div align="center">

```mermaid
flowchart TD
    L1["Layer 1: rocq/theories/ (Rocq 9.3.1, Flocq 4.2.2, Interval 4.11.5)"]
    L1M["9 modules, 214 Qed., 0 Admitted, 60/60 theorems audited"]
    L2["Layer 2: layer2_rust/ (Creusot 0.16, Why3, Kani)"]
    L2M["68 Creusot files (34 + 34), 10 trusted FP, 16 unsafe {, 7 Kani, 9 unit + 10 doc-tests"]
    L3["Layer 3: opgraph/ (C++20 -ffp-contract=off ExprDag + Flocq AST emitter)"]
    L3M["16 B Node/Key, CtaPool, 5 lib + 1 bin + 6 integ + 6 doc-tests, 40 perms, 7 mutations"]
    BR["Seam check: scripts/check_bridge_map.sh (60/60 bijection)"]
    TCB["Residual TCB: Rocq kernel, stdlib axioms, rustc/LLVM, Why3/SMT, CBMC, C++20/NVRTC"]

    L1 --> L1M
    L1M -->|"BRIDGE-MAP.md + bit-exact MoxKCoeffs.v"| L2
    L2 --> L2M
    L2M -->|"Discharges indexing, typestate, and lane structure"| L3
    L3 --> L3M
    L1M --> BR
    L2M --> BR
    L3M --> BR
    BR --> TCB
```

</div>

| Layer | Directory | Proves / Checks | Residual TCB |
| :--- | :--- | :--- | :--- |
| **Layer 1** (`Rocq`) | `rocq/theories/` | Unconditional `error_N_FLT` rounding, Ozaki `i32`/`i64`/reconstruction, TT-SVD projectors, Barlow `PAV` `L2`-optimality & firm non-expansiveness, conditional Wilks, `binary32` Jacobi cast, `mox_k <= 1e-8 K`, permutation-invariant GPU reductions | Rocq kernel, stdlib classical axioms, `coq-interval` primitives (`L1_6`), AST correspondence |
| **Layer 2** (`Creusot` + `Kani`) | `layer2_rust/` | Exhaustive `WithinGroupStorage`, terminating `CmfdController`, overflow-checked `BatchedLaneLayout`, `SharedXsLease`, `mod witness` `ValidatedGrid` + `FloatLookupOps`, universal SIMD `Lane` congruence over arbitrary `n` | `rustc`/LLVM, `creusot-std`, Why3, Alt-Ergo/Z3/CVC5, CBMC bounds, `10` `#[trusted]` FP methods (`simd_lane`), `16` `unsafe {` blocks (`simd_arch`) |
| **Layer 3** (`ExprDag` + emitter) | `opgraph/` | Exact non-reassociating symbolic DAG equality and concrete branch-trace parity for local `cram16_batched.cu` and `cmfd_resident.cu`, `40` CTA perms, `7/7` mutations, mechanical `export_opgraph_flocq` (`OpgraphFlocqAst.v` SHA-256 gate) | Concrete-branch scope, unverified Rust AST emitter, C++/NVRTC/PTXAS compilation, inline PTX (`mma.sync`), dynamic GPU sanitizers |

---

## 2. Layer 1 — Rocq Proof Pipeline & `export_mox_k`

Layer 1 pins `Rocq 9.3.1`, `rocq-stdlib 9.2.0`, `coq-flocq 4.2.2`, and `coq-interval 4.11.5` inside the isolated `atome-rocq` `opam` switch (`rocq/atome-rocq.opam.switch`). The standalone `scripts/export_mox_k/` tool acts as an **untrusted certificate generator** emitting 640 dyadic `(m, e)` pairs; `L1_6_ChebyshevClosures.v` independently proves that those exact values satisfy the target `<= 1e-12` enclosure.

<div align="center">

```mermaid
flowchart TD
    IN["Analytic Carbajo (2001) fresh-MOX correlation"]
    EXP["scripts/export_mox_k (untrusted certificate generator, --check)"]
    COEFFS["rocq/theories/MoxKCoeffs.v (640 exact dyadic pairs)"]
    TH["rocq/theories/L1_1..L1_7.v (Flocq + Interval proofs)"]
    SW["scripts/check_rocq_switch.sh (opam switch lock 10/10)"]
    BUILD["Rocq compilation (rocq/_build/default/theories/)"]
    AX["scripts/check_rocq_axioms.sh (9 files, 214 Qed., 0 Admitted)"]
    AS["scripts/check_rocq_assumptions.sh (60/60 headline theorems)"]

    IN -->|"bit-exact f64 to (m, e)"| EXP
    EXP -->|"SHA-256 locked"| COEFFS
    COEFFS --> TH
    SW --> BUILD
    TH --> BUILD
    BUILD --> AX
    BUILD --> AS
```

</div>

### Layer 1 Module Map (`9` Modules, `214 Qed.`, `0 Admitted`)

| Module | `Qed.` | Classical Engine | Core Guarantee |
| :--- | ---: | :--- | :--- |
| `L1_1_Ozaki.v` | `40` | Ozaki / Ootomo | `i32`/`i64` non-overflow (`G_q = 0`), `z_diag_acc` identity, unconditional `ldexp` loop bound |
| `L1_2_TTQuant.v` | `34` | Oseledets `TT-SVD` | Orthogonal-projector tail bound + `proj_first_k` witnesses, Cauchy–Schwarz `mat_vec_normF_le`, dyadic quant, `0.85x` fallback |
| `L1_3_PAV.v` | `47` | Barlow `PAV` | Exact `pav_l2_optimal`, `pav_firmly_nonexpansive`, `mono_violations = 0`, clamp preservation |
| `L1_4_WilksScreen.v` | `26` | Verified-tail screening | Concrete `merged_val`, conditional deterministic exactness, Bonferroni `alpha_screen` + `finite_uniform_prob` witness |
| `L1_5_F32Precond.v` | `10` | `binary32` Jacobi | Normal-range cast safety + unconditional `error_N_FLT` bound on pre-inverted 2×2 entries |
| `MoxKCoeffs.v` | `2` | `scripts/export_mox_k/` | Exact `64 x 10 = 640` IEEE-754 `(m, e)` pairs (SHA-256 locked) |
| `L1_6_ChebyshevClosures.v` | `30` | Chebyshev Clenshaw | Unconditional `error_N_FLT` (zero `op_ok`), degree-9 Lipschitz, `mox_k <= 1e-8 K` incl. `u` error |
| `L1_7_GpuReductions.v` | `18` | Sequential pass-2 reduction | Arbitrary `Permutation` invariance, depth `h_intra + n_blocks`, unconditional SpMV FMA/non-FMA bounds |
| `OpgraphFlocqAst.v` | `7` | `export_opgraph_flocq` | `4` live `ExprDag` ASTs (`F2R` dyadic constants, `eval_real`, `eval_rnd`, `eval_b64`; SHA-256 locked) |

---

## 3. Layer 2 — Host Panic-Freedom & SIMD Congruence

`layer2_rust/` contains three crates (`host_audit`, `simd_lane`, and isolated hardware leaf `simd_arch`) totaling **`68` proved Creusot files**, **`7/7` Kani harnesses**, and **`9/9` unit + `10/10` doc-tests**, pinned to `nightly-2026-10-26`.

### 3.1 `atome-host-audit` — `CmfdController` State Machine

Enforces `#![deny(clippy::indexing_slicing)]` and `unsafe_code = "forbid"` (`34` Creusot proof files, `4` Kani harnesses, `6/6` unit + `6/6` doc-tests, zero `#[trusted]`). `CmfdController::step` proves budget preservation and strict progress, and `drive_to_termination` proves termination via a decreasing `#[variant]`:

<div align="center">

```mermaid
stateDiagram-v2
    [*] --> Ready: init(max_steps, max_renewals)
    Ready --> Running: step(event)
    Running --> Running: residual > tol and steps < max_steps
    Running --> Converged: residual <= tol
    Running --> FallbackRequired: stalled or max_steps hit
    FallbackRequired --> FallbackExecuted: run_wielandt_with_storage(WithinGroupStorage)
    Converged --> [*]
    FallbackExecuted --> [*]
```

</div>

Companion primitives verified in `atome-host-audit`:
- `WithinGroupStorage`: separates full-storage and compact-storage modes with no empty-slice sentinel.
- `BatchedLaneLayout` and `count_active_lanes`: overflow-checked lane stride indexing.
- `SharedXsLease`: lifetime-bound borrow handle replacing raw pointer-address cache keys.
- `ValidatedGrid` (`mod witness`) + `FloatLookupOps` / `lookup_interval_clamped`: private-field witness type preventing sibling forgery paired with a zero-`#[trusted]` opaque FP trait, safe integer bounds guard, and ZST `#[inline(always)]` `NativeFloatLookup`.

### 3.2 `atome-simd-lane` & `atome-simd-arch` — Opaque-FP Universal SIMD Congruence & Hardware Leaves

Separates algebraic loop structure (`34` Creusot proof files in `simd_lane`, proving universal equivalence for all slice lengths `n` including `load`/`store`) from leaf FP arithmetic (`2` leaf implementations, **`10` `#[trusted]` FP methods**, 5 per leaf) and isolated hardware intrinsics (`simd_arch`: `Neon2Lane` + `Avx2Lane`, **`16` locked `unsafe {` blocks**, `0` `#[trusted]`):

<div align="center">

```mermaid
flowchart TD
    GEN["Generic kernels (axpy, fma_poly, envelope_accum_step, select_clamp)"]
    TRAIT["trait Lane (9 ops: width, splat, load, store, add, sub, mul, fma, clamp_low)"]
    LOGIC["Opaque #[logic(opaque)] FP model (uninterpreted FP ops)"]
    PROOF["Creusot proof (34 files, load/store proved, executable axpy_simd_eq_scalar)"]
    LEAVES["simd_lane: ScalarLane + Simd4Lane (10 trusted FP methods locked)"]
    ARCH["simd_arch: Neon2Lane + Avx2Lane (16 unsafe { blocks locked, 0 trusted)"]
    CHECK["Cross-check: silicon to_bits() tests (15 lengths) + 3 Kani harnesses"]

    GEN --> TRAIT
    TRAIT --> LOGIC
    LOGIC --> PROOF
    TRAIT --> LEAVES
    TRAIT --> ARCH
    PROOF --> CHECK
    LEAVES --> CHECK
    ARCH --> CHECK
```

</div>

---

## 4. Layer 3 — Symbolic `ExprDag` & Branch-Trace Equivalence

`opgraph/` compiles the two local `.cu` kernels (`opgraph/cpp/kernels/cram16_batched.cu` and `opgraph/cpp/kernels/cmfd_resident.cu`) with `double` redirected to a non-reassociating symbolic scalar `opgraph::Real64` (`-std=c++20 -O2 -ffp-contract=off -Wall -Wextra -Werror`) and checks exact canonical topological DAG equality and concrete branch-decision trace parity against Rust mirrors:

<div align="center">

```mermaid
sequenceDiagram
    participant T as tests/opgraph_equiv.rs
    participant C as cpp/opgraph_harness.cpp (-Werror)
    participant CU as cpp/kernels/*.cu
    participant R as Rust mirrors

    T->>C: Compile and run harness
    C->>CU: #include with opgraph::Real64 (12 ops)
    CU->>C: CtaPool (24 S_4 + 16 grid=6)
    C-->>T: Canonical S-expr + branch trace
    T->>R: Run Rust mirror on identical inputs
    R-->>T: Canonical S-expr + branch trace
    T->>T: Assert exact DAG and branch-trace equality
    T->>C: Run 3 toy + 3 live .cu + trace-divergence mutations
    C-->>T: All 7 negative mutations caught
```

</div>

### Layer 3 Scope & Guardrails

- **Compact 16-byte representation:** Both C++ (`expr_dag.h`) and Rust (`src/lib.rs`) pack `Node` and `Key` into 16 bytes (`3 × u32` + 1-byte `Op`), storing input labels and IEEE-754 constant bits in dense side tables and canonicalizing graphs in `O(|DAG|)` post-order via a reusable dense remap buffer.
- **Persistent `CtaPool` reuse:** `opgraph_harness.cpp` spawns one 256-thread worker pool and reuses it across all 40 CTA arrival permutations (`24` `S_4` + `16` `grid=6`).
- **12 `Op` variants** (`Input`, `Const`, `Add`, `Sub`, `Mul`, `Div`, `Neg`, `Fma`, `Abs`, `Sqrt`, `Max`, `Min`), compound assignments (`+=`, `-=`, `*=`, `/=`), and value comparisons match between C++ and Rust.
- **Concrete-branch scope:** DAG equivalence and branch traces certify the exact expression graph along exercised concrete branch paths (not universal quantification over all inputs or all PTX optimizations).

---

## 5. Local Verification & Fail-Closed CI Gate

Every check in `Makefile` maps directly to the five parallel jobs in `.github/workflows/ci.yml`, converging on one required status check (`ci-gate`). The `creusot-replay` job runs inside `ghcr.io/atome-project/creusot-why3:0.16` (wired into `ci-gate`, awaiting initial public GHCR image publish):

<div align="center">

```mermaid
flowchart TD
    PUSH["PR / Push"]
    J1["fast-checks (nightly-2026-10-26): axioms, bridge-map 60/60, check-trusted, doc-check, layer2 tests"]
    J2["rocq-replay (atome-rocq.opam.switch): switch lock 10/10, Rocq build, 60/60 assumptions"]
    J3["opgraph-and-export (nightly-2026-10-26): export-mox-k-check, export-opgraph-flocq-check, opgraph"]
    J4["kani-verify (stable CLI, Kani 0.68.0): 7/7 harnesses"]
    J5["creusot-replay (ghcr.io/atome-project/creusot-why3:0.16): 68 Creusot/Why3 files"]
    GATE["ci-gate (single required branch-protection check)"]

    PUSH --> J1
    PUSH --> J2
    PUSH --> J3
    PUSH --> J4
    PUSH --> J5
    J1 --> GATE
    J2 --> GATE
    J3 --> GATE
    J4 --> GATE
    J5 --> GATE
```

</div>

| Command | What It Verifies |
| :--- | :--- |
| `make check-all` | Runs the complete standalone verification suite end-to-end |
| `make fmt-check` | `rustfmt`, `clang-format`, SPDX headers, 90/79/80-col banners, `32 UNSAFE` banners, `#[trusted] == 10` |
| `make check-trusted` | Exact `#[trusted]` (`simd_lane=10`, others `0`) and `unsafe {` (`simd_arch=16`, others `0`) lock |
| `make doc-check` | `RUSTDOCFLAGS="-D warnings" cargo doc` across `layer2_rust`, `opgraph`, `scripts/export_mox_k` + `16` doc-tests |
| `make rocq` | Out-of-tree compilation of `rocq/theories/*.v` into `rocq/_build/` |
| `make check-rocq-switch` | Verifies `10/10` installed `opam` packages match `rocq/atome-rocq.opam.switch` |
| `make check-axioms-strict` | Zero `Admitted`/`admit.`/`Abort.`/`Axiom`/`Parameter`/`Conjecture` (`9` files, `214 Qed.`) |
| `make check-assumptions` | Exact `Print Assumptions` check on `60` headline Layer 1 theorems |
| `make export-mox-k-check` | Streaming check verifying `rocq/theories/MoxKCoeffs.v` SHA-256 matches Carbajo (2001) generator |
| `make export-opgraph-flocq-check` | Verifies `rocq/theories/OpgraphFlocqAst.v` SHA-256 matches live `opgraph` mirrors |
| `make check-bridge-map` | Machine-checked `60/60` theorem bijection + local identifier checks |
| `make layer2` | `9/9` unit tests, `clippy -D warnings`, `68` Creusot replay files (`34 + 34`), `7/7` Kani harnesses |
| `make opgraph` | `5` lib + `1` bin unit + `6` integration tests (branch traces, `40` CTA perms, `7/7` mutations caught) |
| `make rocq-clean` | Deletes `rocq/_build/` and any stray compiled artifacts |

---

## Further Reading

- [`PROBLEM.md`](PROBLEM.md) — bounded benchmark problem specification
- [`OVERVIEW.md`](OVERVIEW.md) — directory layout and isolation boundaries
- [`PROOF-LAYERS.md`](PROOF-LAYERS.md) — formal obligations, techniques, and hypotheses
- [`BRIDGE-MAP.md`](BRIDGE-MAP.md) — machine-checked `60/60` theorem-to-artifact bijection
- [`TCB-BOUNDARIES.md`](TCB-BOUNDARIES.md) — threat model, non-goals, and mandatory caveats
- [`TESTING-AND-PROMOTION.md`](TESTING-AND-PROMOTION.md) — six verification gates and live audit status
- [`opgraph/NVRTC_FLAGS.md`](../opgraph/NVRTC_FLAGS.md) — NVRTC strict flag hardening protocol

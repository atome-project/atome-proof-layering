# Overview — `atome-proof-layering`

**`atome-proof-layering`** is a **standalone layered formal verification demonstrator**. It houses three self-contained verification layers (`rocq/`, `layer2_rust/`, `opgraph/`), their audit scripts, and the machine-checked bridge map connecting them — with zero external repository dependencies.

For the mathematical problem statement being verified, see [`PROBLEM.md`](PROBLEM.md).

---

## Documentation Map

| Document | Purpose |
| :--- | :--- |
| [`PROBLEM.md`](PROBLEM.md) | Bounded benchmark problem specification (Layer 1 algorithms, Layer 2 Rust components, Layer 3 CUDA kernels) |
| [`ARCHITECTURE-GUIDE.md`](ARCHITECTURE-GUIDE.md) | Visual walkthrough with centered Mermaid diagrams covering all layers and CI |
| [`PROOF-LAYERS.md`](PROOF-LAYERS.md) | Detailed obligation catalog, proof techniques, and formal hypotheses |
| [`BRIDGE-MAP.md`](BRIDGE-MAP.md) | Machine-checked `60/60` Layer 1 ↔ Layer 2 ↔ Layer 3 theorem-to-artifact bijection |
| [`TCB-BOUNDARIES.md`](TCB-BOUNDARIES.md) | Trusted Computing Base matrix, explicit non-goals, and mandatory caveats |
| [`TESTING-AND-PROMOTION.md`](TESTING-AND-PROMOTION.md) | Six verification gates with live pass/pending audit status |
| [`OVERVIEW.md`](OVERVIEW.md) | Directory structure, local verification flow, and isolation boundaries (this file) |

---

## Directory Structure

```text
.
├── .github/workflows/ci.yml              # CI (fast-checks, rocq-replay, opgraph-and-export, kani-verify, creusot-replay, ci-gate)
├── .clang-format                         # C++20 formatting configuration
├── LICENSE                               # MIT License
├── Makefile                              # Unified standalone verification targets
├── README.md                             # Entry point, layer summary, and quick start
├── rustfmt.toml                          # Rust formatting configuration
├── doc/
│   ├── ARCHITECTURE-GUIDE.md             # Visual Mermaid architecture guide
│   ├── BRIDGE-MAP.md                     # Machine-checked 60/60 theorem <-> artifact map
│   ├── OVERVIEW.md                       # This document
│   ├── PROBLEM.md                        # Bounded benchmark problem specification
│   ├── PROOF-LAYERS.md                   # Formal obligations, techniques, and hypotheses
│   ├── TCB-BOUNDARIES.md                 # TCB matrix, non-goals, and mandatory caveats
│   └── TESTING-AND-PROMOTION.md          # Six verification gates and live audit status
├── layer2_rust/
│   ├── Cargo.toml                        # Workspace: host_audit + simd_lane + simd_arch (creusot-std 0.16)
│   ├── README.md                         # Layer 2 workspace overview
│   ├── rust-toolchain.toml               # Pinned nightly-2026-10-26
│   ├── why3find.json                     # Prover profile (Alt-Ergo, Z3, CVC5)
│   ├── host_audit/                       # Host controller, mod witness ValidatedGrid & FloatLookupOps (34 Creusot, 4 Kani, 6 unit + 6 doc-tests)
│   ├── simd_lane/                        # Opaque-FP SIMD Lane crate (34 Creusot, 0 unsafe, 10 trusted FP, 3 Kani, 2 unit + 4 doc-tests)
│   └── simd_arch/                        # Isolated NEON/AVX2 intrinsics (16 locked unsafe {, 0 trusted, 1 silicon unit test)
├── opgraph/
│   ├── .clangd                           # C++20 clangd include/flag config for opgraph/cpp/
│   ├── Cargo.toml                        # atome-opgraph crate (unsafe_code = "forbid", zero panics)
│   ├── NVRTC_FLAGS.md                    # NVRTC strict FP flag spec & live-GPU validation protocol
│   ├── README.md                         # Symbolic ExprDag, branch-trace & Flocq emitter suite
│   ├── cpp/expr_dag.h                    # Thread-safe 16 B packed Node/Key + side-table C++20 symbolic scalar
│   ├── cpp/opgraph_harness.cpp           # Host CUDA shim + reusable CtaPool driver over local .cu kernels
│   ├── cpp/kernels/                      # Local CUDA C++20 kernels (cram16_batched.cu, cmfd_resident.cu)
│   ├── src/lib.rs                        # Pure Rust 16 B packed ExprDag, dyadic/Flocq emitter & mirrors (5 unit + 6 doc-tests)
│   ├── src/bin/export_opgraph_flocq.rs   # Unverified Rust AST emitter + FIPS-180-4 SHA-256 --check gate (1 unit test)
│   └── tests/opgraph_equiv.rs            # Compilation (-Werror), DAG equality, branch traces, 40 perms & 7 mutations (6 tests)
├── rocq/
│   ├── README.md                         # Build layout, editor setup, and opam switch instructions
│   ├── _CoqProject                       # VSRocq/CoqIDE loadpath -> _build/default/theories
│   ├── _RocqProject                      # Rocq 9.x equivalent of _CoqProject
│   ├── atome-rocq.opam.switch            # Pinned opam switch lock (Rocq 9.3.1, Flocq 4.2.2, Interval 4.11.5)
│   ├── dune-project                      # Dune project config for out-of-tree compilation
│   └── theories/
│       ├── dune                          # Rocq theory declaration (AtomeProof)
│       ├── MoxKCoeffs.v                  # Bit-exact 64x10 MOX conductivity coeffs (2 Qed.)
│       ├── L1_1_Ozaki.v                  # INT8->i64->FP64 Ozaki bounds & unconditional ldexp loop (40 Qed.)
│       ├── L1_2_TTQuant.v                # Orthogonal projectors + proj_first_k + dyadic TT quant (34 Qed.)
│       ├── L1_3_PAV.v                    # PAV L2-optimality & firm non-expansiveness (47 Qed.)
│       ├── L1_4_WilksScreen.v            # Conditional Wilks + finite_uniform_prob (26 Qed.)
│       ├── L1_5_F32Precond.v             # Normal-range f32 Jacobi reciprocal guard (10 Qed.)
│       ├── L1_6_ChebyshevClosures.v      # Degree-9 x 64 Chebyshev k(T) vs 1e-8 K (30 Qed.)
│       ├── L1_7_GpuReductions.v          # CTA-perm invariance, seq pass-2 & SpMV bounds (18 Qed.)
│       └── OpgraphFlocqAst.v             # Generated 4 live ExprDag ASTs, F2R + eval_rnd + eval_b64 (7 Qed.)
└── scripts/
    ├── check_bridge_map.sh               # 60/60 theorem bijection + local file/harness checker
    ├── check_cpp_style.sh                # C++20 style and clang-format checker
    ├── check_rocq_assumptions.sh         # Print Assumptions audit (exact count == 60)
    ├── check_rocq_axioms.sh              # Zero-Admitted / Abort / axiom scanner
    ├── check_rocq_style.sh               # Rocq style and clean-tree checker
    ├── check_rocq_switch.sh              # Isolated atome-rocq opam switch lock check (10/10)
    ├── check_rust_style.sh               # Rust/TOML style, UNSAFE & #[trusted]==10 lock
    ├── check_trusted_count.sh            # Exact #[trusted] (simd_lane=10) & unsafe { (simd_arch=16) lock
    └── export_mox_k/                     # Standalone DCT-II Carbajo (2001) exporter + streaming CompareWriter --check
```

---

## Local Verification Flow

```text
  atome-proof-layering (standalone)
  ├── scripts/export_mox_k/  -> rocq/theories/MoxKCoeffs.v (streaming SHA-256 verified)
  ├── opgraph/src/bin/export_opgraph_flocq.rs -> rocq/theories/OpgraphFlocqAst.v (SHA-256 --check)
  ├── rocq/theories/         -> Layer 1: Rocq 9.3.1 / Flocq 4.2.2 / Interval 4.11.5 (9 files, 214 Qed., 60/60 audited)
  ├── layer2_rust/           -> Layer 2: host_audit (34 Creusot, 4 Kani) + simd_lane (34 Creusot, 10 trusted FP, 3 Kani) + simd_arch (16 unsafe {)
  ├── opgraph/               -> Layer 3: 16 B packed ExprDag + branch traces (5 lib + 1 bin unit + 6 integration + 6 doc-tests, 40 perms, 7/7 mutations)
  └── doc/BRIDGE-MAP.md      -> Machine-checked 60/60 theorem <-> local artifact index
```

---

## Isolation Boundaries

- **Self-contained.** Every proof, kernel, coefficient generator, and audit script runs without external repository checkouts.
- **Isolated `opam` switch.** Rocq, Flocq, and Interval are pinned in `atome-rocq` (`rocq/atome-rocq.opam.switch`).
- **Out-of-tree compilation.** All compiled Rocq artifacts stay strictly under `rocq/_build/`.

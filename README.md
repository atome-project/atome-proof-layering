# atome-proof-layering

A standalone repository demonstrating a three-layer formal verification methodology on a small, bounded scientific-computing problem: core numerical algorithms, Rust host control and SIMD loops, and CUDA C++20 kernels extracted from a coupled solver core.

See [`doc/PROBLEM.md`](doc/PROBLEM.md) for the exact benchmark problem specification and [`doc/ARCHITECTURE-GUIDE.md`](doc/ARCHITECTURE-GUIDE.md) for a visual walkthrough of how the three layers connect.

---

## Verification Layers

| Layer | Toolchain & Location | What Is Verified | Status |
| :--- | :--- | :--- | :--- |
| **Layer 1** | **Rocq 9.3.1** + **Flocq 4.2.2** + **Interval 4.11.5** (`rocq/`) | Unconditional IEEE-754 `error_N_FLT` rounding, Ozaki `i32`/`i64` non-overflow & `ldexp` reconstruction, TT-SVD projectors (+ concrete `proj_first_k`), Barlow `PAV` weighted `L2`-optimality & firm non-expansiveness, conditional Wilks screening (+ concrete `finite_uniform_prob`), `binary32` 2×2 Jacobi cast, degree-9 Chebyshev `k(T)` (`<= 1e-8 K` incl. `u` error), permutation-invariant two-pass GPU reductions & SpMV | **Proved** (`8` files, **`207 Qed.`**, `0 Admitted`, **`54/54`** headline theorems audited) |
| **Layer 2** | **Creusot 0.16 / Why3** + **Kani** (`layer2_rust/`) | Mode-safe `WithinGroupStorage`, terminating `CmfdController`, overflow-checked `BatchedLaneLayout`, lifetime-bound `SharedXsLease`, and universal SIMD `Lane` congruence over arbitrary slice lengths (`load`/`store` proved; `2` leaf impls / **`10`** `#[trusted]` FP methods locked in CI) | **Proved** (**`58`** Creusot proof files, **`4/4`** Kani harnesses, **`7/7`** tests) |
| **Layer 3** | **C++20** `-ffp-contract=off -Werror` symbolic `ExprDag` vs Rust mirrors (`opgraph/`) | Exact non-reassociating DAG equality and concrete branch-decision trace parity for `cram16_batched.cu` and `cmfd_resident.cu`, full-branch `cram16_branches` fixture, `40` permuted CTA arrival schedules, and `7/7` negative mutations/trace-divergence tests | **Verified** (`3` unit + `6` integration tests) |

**Scope:** Every artifact certifies floating-point error bounds, algebraic/projector properties, Rust memory/typestate/SIMD congruence, or symbolic expression-graph equivalence. Monolithic PDE/ODE discretization convergence, GPU compiler/hardware correctness, and regulatory certification are outside scope; see [`doc/TCB-BOUNDARIES.md`](doc/TCB-BOUNDARIES.md) for the complete trust matrix and mandatory caveats.

---

## Quick Start

```bash
make check-all           # Run every local verification check end-to-end
make fmt                 # Format Rust (rustfmt.toml) and C++20 (.clang-format)
make fmt-check           # Enforce formatting, SPDX headers, unsafe/trusted locks
make rocq                # Build rocq/theories/*.v out-of-tree into rocq/_build/
make check-axioms-strict # Fail closed on Admitted/admit./Abort./Axiom/Parameter/Conjecture
make check-assumptions   # Print Assumptions audit on all 54 headline Layer 1 theorems
make export-mox-k-check  # Verify MoxKCoeffs.v matches the Carbajo (2001) SHA-256
make check-bridge-map    # Verify 54/54 theorem bijection and local artifact links
make layer2              # Unit tests, clippy -D warnings, Creusot replay, and Kani
make opgraph             # C++20 (-ffp-contract=off) <-> Rust ExprDag & mutation suite
make rocq-clean          # Remove rocq/_build/ and any stray compiled artifacts
```

---

## Documentation & Layout

For the full repository directory tree, local verification flow, and isolation boundaries, see [`doc/OVERVIEW.md`](doc/OVERVIEW.md).

- [`doc/PROBLEM.md`](doc/PROBLEM.md) — bounded benchmark problem specification
- [`doc/ARCHITECTURE-GUIDE.md`](doc/ARCHITECTURE-GUIDE.md) — visual Mermaid guide to the verification stack and CI
- [`doc/PROOF-LAYERS.md`](doc/PROOF-LAYERS.md) — mathematical obligations, formal hypotheses, and proof techniques
- [`doc/BRIDGE-MAP.md`](doc/BRIDGE-MAP.md) — machine-checked `54/54` theorem-to-artifact bijection
- [`doc/TCB-BOUNDARIES.md`](doc/TCB-BOUNDARIES.md) — Trusted Computing Base matrix, non-goals, and caveats
- [`doc/TESTING-AND-PROMOTION.md`](doc/TESTING-AND-PROMOTION.md) — six verification gates and current audit status

## License

MIT License ([`LICENSE`](LICENSE)).

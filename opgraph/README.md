# Layer 3 — Symbolic CUDA ↔ Rust Mirror Op-Graph Equivalence

Compiles local `.cu` kernels (`cpp/kernels/cram16_batched.cu` and `cpp/kernels/cmfd_resident.cu`) against a strict non-reassociating C++20 symbolic `ExprDag` scalar (`opgraph::Real64`), checking exact canonical topological DAG equality (`-std=c++20 -O2 -ffp-contract=off -Wall -Wextra -Werror`) and concrete branch-decision trace parity against pure Rust mirrors across exercised inputs and permuted CTA arrival schedules.

---

## Verified Suite (`make opgraph` — `5` Lib Unit + `1` Bin Unit + `6` Integration + `6` Doc-Tests)

| Test | Kernel / Scope | Check | Result |
| :--- | :--- | :--- | :--- |
| `opgraph_cram16_matches_unmodified_cu` | `cram16_batched.cu` (`cram16_batched_ipf_f64`) | 2-zone × 3-row × 8-pole complex IPF Gaussian elimination + branch trace | ✅ **6/6** output DAGs + trace bit-identical |
| `opgraph_cram16_all_branches_and_trace_match` | `cram16_batched.cu` (`cram16_branches` fixture) | Covers zero-skip, partial-pivot swap, both sides of `dev_cmag_safe`/`dev_cdiv_smith`, and `clamp_neg` | ✅ **3/3** DAGs + full trace (`<T/<F/=T/=F/>T/>F/GT/GF`) identical |
| `opgraph_cmfd_fission_and_scale_match_unmodified_cu` | `cmfd_resident.cu` (`cmfd_fission_f64`, `cmfd_scale_copy_f64`, `cmfd_scale_f64`) | 4 cells × 2 groups fission + scale kernels | ✅ **24/24** output DAGs bit-identical |
| `opgraph_cmfd_dot3_permuted_schedule_matches_blocked_dot3` | `cmfd_resident.cu` (`coarse_dot3_last_block`) | All `4! = 24` `S_4` (`grid=4`) + `16` `grid=6` CTA arrival permutations vs `blocked_dot3` mirror | ✅ **40/40** schedules identical |
| `opgraph_extra_ops_fma_max_min_assign_match_cpp` | All 12 `Op` variants + `*=`/`/=` | `fma`, `max`, `min`, `*=`, `/=` C++ ↔ Rust parity | ✅ Exact match |
| `opgraph_negative_mutations_are_caught` | Toy + live `.cu` + branch-trace negative mutations | `3/3` toy `expr_dag` checks, `3/3` live mirror-vs-`.cu` mutations (`cmfd_scale`, `cmfd_fission`, `coarse_dot3_last_block`), plus branch-trace divergence check | ✅ **7/7** caught |
| `shared_global_arena_works_across_threads` (unit) | Shared global `DagArena` | Multi-threaded recording matching C++ `std::mutex` | ✅ Green |
| `real64_comparisons_match_values` (unit) | `PartialEq`/`PartialOrd` on `Real64` | Value comparisons against `Real64` and `f64` | ✅ Green |
| `branch_trace_records_all_comparison_tags` (unit) | `DagArena::branch_trace` | All 6 comparison tags (`=`, `!`, `<`, `L`, `>`, `G`) record exact `T`/`F` outcomes | ✅ Green |
| `exact_dyadic_roundtrips_and_rejects_non_finite` (unit) | `f64_to_exact_dyadic` | Bit-exact `(m, e)` decomposition for normals/subnormals/zeros and rejection of `NaN`/`±Inf` | ✅ Green |
| `flocq_emitter_shares_subgraphs_and_preserves_fma_contract` (unit) | `Real64::to_flocq_rocq` | `let`-shared DAG bindings and single-rounding `EFma` vs unfused `EAdd (EMul ...)` | ✅ Green |
| `sha256_matches_abc_vector` (bin unit) | `export_opgraph_flocq` | Pure-Rust FIPS-180-4 SHA-256 self-test against NIST `"abc"` vector | ✅ Green |

> **Input-Dependent Branching Limitation:** Both C++ `opgraph::Real64` and Rust `Real64` evaluate comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`) on their concrete `.val` field. Consequently, DAG equivalence certifies the **specific branch paths exercised by the test inputs** (e.g., `cdiv_smith` / `cmag_safe` branches) — it is not universally quantified over all possible inputs.

---

## Architecture

- **16-byte packed `Node` / `Key` + side tables:** Both C++ (`cpp/expr_dag.h`) and Rust (`src/lib.rs`) pack every DAG node and hash-consing key into 16 bytes (`3 × u32` operand slots + 1-byte `Op` tag, align `4`). Named input strings live in `input_labels` (`std::string_view` / `Arc<str>`) and literal IEEE-754 `u64` bit patterns live in `const_bits`, keeping interior nodes compact and distinguishing `-0.0` from `+0.0`.
- **Strict non-reassociating interning:** Operations are hash-consed strictly on `(op, a, b, c)` using 64-bit FNV-1a with zero commutativity or associativity folding; literal constants remain lazily uninterned in C++ (`kUninternedConst`) so `__constant__` arrays survive `arena().reset()`.
- **Deterministic `O(|DAG|)` canonicalization:** `sexpr_into` (C++) and `DagArena::sexpr` (Rust) perform a DFS post-order walk over a reusable dense `scratch_remap` buffer, assigning fresh local IDs `#0..#(k-1)` so serialized graphs are independent of global arena allocation order.
- **Persistent `CtaPool` reuse:** `cpp/opgraph_harness.cpp` spawns a single 256-thread worker pool and reuses it across all `40` CTA arrival permutations (`24` `S_4` + `16` `grid=6`) via `start_`/`done_` barriers while honoring `__syncthreads` and warp-0 `__shfl_down_sync`.

---

## Files

| Path | Role |
| :--- | :--- |
| `cpp/expr_dag.h` | Thread-safe 16 B packed `Node`/`Key` + side-table `DagArena` & `opgraph::Real64` (`12` ops, `O(\|DAG\|)` `sexpr_into`, zero reassociation) |
| `cpp/opgraph_harness.cpp` | Minimal host CUDA shim + persistent `CtaPool` driver `#include`-ing local `.cu` kernels |
| `cpp/kernels/` | Self-contained CUDA C++20 kernels (`cram16_batched.cu`, `cmfd_resident.cu`) |
| `src/lib.rs` | Shared Rust 16 B packed `ExprDag` (`12` ops, `*=`, `/=`, `PartialEq`/`PartialOrd`, zero panics), `f64_to_exact_dyadic`, `emit_flocq_rocq`, and exact kernel mirrors |
| `src/bin/export_opgraph_flocq.rs` | Mechanical emitter writing `../rocq/theories/OpgraphFlocqAst.v` (`4` live ASTs, pure-Rust FIPS-180-4 SHA-256, `--check` drift gate) |
| `tests/opgraph_equiv.rs` | Compiles C++20 harness (`-Werror`), compares canonical DAGs, validates `40` perms, extra ops & `7/7` negative mutations |
| [`NVRTC_FLAGS.md`](NVRTC_FLAGS.md) | NVRTC strict floating-point flag specification & live-GPU validation protocol |

## Emitter TCB & Scope

`export_opgraph_flocq` is an **unverified Rust AST emitter** gated by a byte-for-byte SHA-256 freshness check (`make export-opgraph-flocq-check`, embedded canonical ExprDag sexprs SHA-256 `bdfff57e98e24f0d66e1a39ce379e07b68549819b819d7e7adca4ee20cb42a3a`). Constants are emitted as exact dyadic `F2R (Float radix2 m k)` pairs (never decimal strings), and `EFma` is kept distinct from unfused `EAdd (EMul ...)`. Rocq/Flocq proves properties over the emitted ASTs under `eval_real`, `eval_rnd` (`round radix2 (FLT_exp (-1074) 53) ZnearestE`), and `eval_b64` (`Binary.Bplus`/`Bmult`/`Bfma`); it does **not** prove `rustc`/LLVM or NVRTC/PTXAS lowering correctness.

## Usage

```bash
make opgraph
make export-opgraph-flocq-check
# or directly:
cargo test --manifest-path opgraph/Cargo.toml -- --nocapture
RUSTDOCFLAGS="-D warnings" cargo doc --manifest-path opgraph/Cargo.toml --no-deps --locked
```

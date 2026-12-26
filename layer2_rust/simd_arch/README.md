# Hardware SIMD `Lane` Leaf Implementations (`atome-simd-arch`)

Isolated hardware backend crate implementing [`atome_simd_lane::Lane`](../simd_lane/README.md) using `core::arch` intrinsics. Excluded from Creusot deductive proofs (`workspace.metadata.creusot.default-members`) so all `unsafe {` intrinsic calls stay quarantined in one audited file with **`0` `#[trusted]`** attributes.

- **Exact `unsafe {` lock:** **`16`** blocks in `src/lib.rs` (8 NEON + 8 AVX2), each wrapped in symmetric 90-column `UNSAFE` banners with `// SAFETY:` justifications and locked by `make check-trusted` (`scripts/check_trusted_count.sh`).
- **Zero `#[trusted]`:** no Creusot trust assumptions anywhere in this crate.
- **Supported targets & contracts:**
  - `aarch64`: **`Neon2Lane`** (`W = 2`, `float64x2_t`). `Neon2Lane::fma(self, mul_rhs, add_rhs)` calls ARM NEON's accumulator-first `vfmaq_f64(add_rhs.0, self.0, mul_rhs.0)` to compute `add_rhs + self * mul_rhs`.
  - `x86_64` (`avx2` + `fma`): **`Avx2Lane`** (`W = 4`, `__m256d`). Gated at compile time on `cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma"))`; callers shipping binaries built with those features enabled must ensure the executing CPU supports both AVX2 and FMA (e.g., runtime `is_x86_feature_detected!` dispatch) or execution is undefined behavior (`SIGILL`).
- **Checks:** bit-exact `f64::to_bits()` silicon differential test (`1` unit test on `aarch64`/`avx2+fma`, `0` doc-tests) against `ScalarLane` across 15 slice lengths (`n ∈ {0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 63, 64, 65}`) for all 4 proved generic kernels.

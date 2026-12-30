#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Runs Faial static data-race-freedom (DRF) verification across every CUDA
# kernel source in opgraph/cpp/kernels/*.cu.
#
# When `faial-drf` is installed in PATH (e.g. inside the
# ghcr.io/atome-project/faial-drf:2026.12 CI container), executes
# `faial-drf "$f"` on every kernel and fails closed on any error.
# When `faial-drf` is not installed:
#   - exits 1 if ATOME_REQUIRE_FAIAL=1
#   - otherwise verifies header-free NVRTC cleanliness (no `#include`) and
#     balanced `/*@` / `@*/` Faial DRF annotations on every `.cu` file.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
KERNEL_DIR="${ROOT_DIR}/opgraph/cpp/kernels"

shopt -s nullglob
cu_files=("${KERNEL_DIR}"/*.cu)
shopt -u nullglob

if [[ "${#cu_files[@]}" -eq 0 ]]; then
  echo "error: no .cu files found under '${KERNEL_DIR}'" >&2
  exit 1
fi

if command -v faial-drf >/dev/null 2>&1; then
  per_kernel_timeout="${FAIAL_KERNEL_TIMEOUT:-120}"
  failed=0
  passed_cnt=0
  timeout_cnt=0
  fail_cnt=0
  for f in "${cu_files[@]}"; do
    rel="${f#"${ROOT_DIR}/"}"
    echo "==> faial-drf --list-kernels ${rel}"
    listed=()
    while IFS= read -r k; do
      if [[ -n "${k}" ]]; then
        listed+=("${k}")
      fi
    done < <(faial-drf --list-kernels "${f}")
    if [[ "${#listed[@]}" -eq 0 ]]; then
      echo "FAIL: faial-drf --list-kernels returned empty for ${rel}" >&2
      failed=1
      fail_cnt=$((fail_cnt + 1))
      continue
    fi
    for k in "${listed[@]}"; do
      echo "==> faial-drf --kernel ${k} ${rel} (timeout=${per_kernel_timeout}s)"
      rc=0
      timeout "${per_kernel_timeout}" faial-drf --kernel "${k}" "${f}" || rc=$?
      if [[ "${rc}" -eq 0 ]]; then
        echo "SUMMARY PASS    ${rel}:${k}"
        passed_cnt=$((passed_cnt + 1))
      elif [[ "${rc}" -eq 124 ]]; then
        echo "SUMMARY TIMEOUT ${rel}:${k} (>${per_kernel_timeout}s)" >&2
        timeout_cnt=$((timeout_cnt + 1))
        failed=1
      else
        echo "SUMMARY FAIL    ${rel}:${k} (rc=${rc})" >&2
        fail_cnt=$((fail_cnt + 1))
        failed=1
      fi
    done
  done
  echo "SUMMARY TOTAL: pass=${passed_cnt} timeout=${timeout_cnt} fail=${fail_cnt}"
  if [[ "${failed}" -ne 0 ]]; then
    exit 1
  fi
  echo "PASS: faial-drf verified ${passed_cnt} kernel(s) across ${#cu_files[@]} CUDA kernel file(s)."
  exit 0
fi

if [[ "${ATOME_REQUIRE_FAIAL:-0}" == "1" ]]; then
  echo "error: faial-drf not found in PATH and ATOME_REQUIRE_FAIAL=1" >&2
  exit 1
fi

errors=0
for f in "${cu_files[@]}"; do
  rel="${f#"${ROOT_DIR}/"}"
  if grep -nE '^[[:space:]]*#[[:space:]]*include\b' "${f}" >/dev/null; then
    echo "FAIL: ${rel} contains #include (must remain header-free for NVRTC)" >&2
    errors=1
  fi
  open_cnt="$(grep -c '/\*@' "${f}" || true)"
  close_cnt="$(grep -c '@\*/' "${f}" || true)"
  if [[ "${open_cnt}" -eq 0 ]]; then
    echo "FAIL: ${rel} missing Faial DRF annotations (/*@ ... @*/)" >&2
    errors=1
  elif [[ "${open_cnt}" -ne "${close_cnt}" ]]; then
    echo "FAIL: ${rel} unbalanced Faial DRF annotations (open=${open_cnt}, close=${close_cnt})" >&2
    errors=1
  else
    echo "OK   ${rel} (header-free, ${open_cnt} Faial annotation block(s))"
  fi
done

if [[ "${errors}" -ne 0 ]]; then
  exit 1
fi

echo "NOTE: faial-drf not installed locally; skipped live DRF solver."
echo "      Verified header-free NVRTC cleanliness and /*@...@*/ annotations across ${#cu_files[@]} .cu file(s)."
echo "      Run with ghcr.io/atome-project/faial-drf:2026.12 (ATOME_REQUIRE_FAIAL=1) for full DRF proof."

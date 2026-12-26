#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Locks exact uncommented `#[trusted]` and `unsafe {` counts across atome-proof-layering:
#   - #[trusted]: 10 in layer2_rust/simd_lane/src/lib.rs (2 leaf impls x 5 FP ops), 0 elsewhere
#   - unsafe {:   16 in layer2_rust/simd_arch/src/lib.rs, 0 elsewhere

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

python3 - "${ROOT_DIR}" <<'PY'
import pathlib
import re
import sys

root = pathlib.Path(sys.argv[1])
trusted_re = re.compile(r"#\[\s*trusted\s*\]")
unsafe_block_re = re.compile(r"\bunsafe\s*\{")

def strip_rust_comments_and_strings(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    block = 0
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block > 0:
            if ch == "/" and nxt == "*":
                block += 1
                i += 2
            elif ch == "*" and nxt == "/":
                block -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif ch == "/" and nxt == "/":
            while i < n and src[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "*":
            block = 1
            i += 2
        elif ch == '"':
            i += 1
            while i < n:
                if src[i] == "\\":
                    i += 2
                elif src[i] == '"':
                    i += 1
                    break
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)

def count_in_trees(bases: list[pathlib.Path], pattern: re.Pattern[str]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for base in bases:
        if not base.is_dir():
            continue
        for p in sorted(base.rglob("*.rs")):
            if "target" in p.parts:
                continue
            code = strip_rust_comments_and_strings(p.read_text(encoding="utf-8"))
            hits = len(pattern.findall(code))
            if hits:
                counts[str(p.relative_to(root))] = hits
    return counts

trees = [root / "layer2_rust", root / "opgraph", root / "scripts"]
trusted_hits = count_in_trees(trees, trusted_re)
unsafe_hits = count_in_trees(trees, unsafe_block_re)

expected_trusted = {"layer2_rust/simd_lane/src/lib.rs": 10}
expected_unsafe = {"layer2_rust/simd_arch/src/lib.rs": 16}

errors = []
if trusted_hits != expected_trusted:
    errors.append(f"expected #[trusted] {expected_trusted}, found {trusted_hits}")
if unsafe_hits != expected_unsafe:
    errors.append(f"expected `unsafe {{` {expected_unsafe}, found {unsafe_hits}")

if errors:
    for e in errors:
        print(f"FAIL: {e}", file=sys.stderr)
    sys.exit(1)

print(
    f"PASS: #[trusted] TCB lock verified (simd_lane={sum(trusted_hits.values())}, others=0); "
    f"`unsafe {{` lock verified (simd_arch={sum(unsafe_hits.values())}, others=0)"
)
PY

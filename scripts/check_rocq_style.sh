#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Structural style checker for Rocq theory files under rocq/theories/ (80-col banners,
# SPDX header, native ASCII <=/>= policy, and out-of-tree build cleanliness).
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$REPO_ROOT"

python3 - <<'PY'
import pathlib
import sys

theories = sorted(pathlib.Path("rocq/theories").glob("*.v"))
if not theories:
    print("error: no .v files found under rocq/theories/", file=sys.stderr)
    sys.exit(1)

issues = 0
banners = 0

for p in theories:
    text = p.read_text(encoding="utf-8")
    lines = text.splitlines()
    if not lines or lines[0] != "(* SPDX-License-Identifier: MIT *)":
        print(f"{p}:1: missing or wrong SPDX header")
        issues += 1
    file_banners = 0
    for idx, line in enumerate(lines, start=1):
        if line.startswith("(* ===") or line.startswith("(* ---"):
            banners += 1
            file_banners += 1
            if len(line) != 80:
                print(f"{p}:{idx}: banner length {len(line)} != 80")
                issues += 1
        if "≤" in line or "≥" in line:
            print(f"{p}:{idx}: forbidden Unicode comparison symbol (use ASCII <= / >=)")
            issues += 1
    if file_banners == 0:
        print(f"{p}: missing 80-column section banner")
        issues += 1

stray_exts = (".vo", ".vok", ".vos", ".glob", ".aux", ".cache")
for p in sorted(pathlib.Path("rocq/theories").iterdir()):
    if p.is_file() and (p.name.endswith(stray_exts) or p.name.startswith(".")):
        print(f"{p}: stray artifact inside rocq/theories/ (must live in rocq/_build/)")
        issues += 1

print(f"AUDITED {len(theories)} Rocq files, {banners} banners, {issues} issues")
sys.exit(1 if issues > 0 else 0)
PY

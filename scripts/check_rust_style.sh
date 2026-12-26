#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Structural style checker for atome-proof-layering Rust & Cargo.toml files
# (90-column layout).
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$REPO_ROOT"

awk_prog='
BEGIN {
    issues = 0
    banners = 0
    unsafe_banners = 0
    trusted_count = 0
    expected_trusted = 10
    files = 0
    file_banners = 0
}
FNR == 1 {
    if (files > 0) {
        if (in_unsafe) {
            printf "%s: unclosed UNSAFE banner at EOF\n", prev_file
            issues++
        }
        if (expect_tests_banner || expect_tests_close) {
            printf "%s: incomplete tests section dashed box at EOF\n", prev_file
            issues++
        }
        if (file_banners == 0) {
            printf "%s: missing 90-column section banner\n", prev_file
            issues++
        }
    }
    prev_file = FILENAME
    files++
    file_banners = 0
    delete seen_banner
    is_toml = (FILENAME ~ /\.toml$/)
    in_unsafe = 0
    unsafe_has_safety = 0
    expect_safety = 0
    expect_tests_banner = 0
    expect_tests_close = 0
    prev_line = ""
    in_block_comment = 0

    expected_spdx = is_toml ? "# SPDX-License-Identifier: MIT" : "// SPDX-License-Identifier: MIT"
    line1 = $0
    sub(/\r$/, "", line1)
    if (line1 != expected_spdx) {
        printf "%s:1: missing or wrong SPDX header (expected `%s`)\n", FILENAME, expected_spdx
        issues++
    }
    next
}
{
    line = $0
    sub(/\r$/, "", line)

    if (is_toml) {
        if (line ~ /^# - .* - #$/) {
            banners++
            file_banners++
            if (length(line) != 90) {
                printf "%s:%d: TOML banner length %d != 90\n", FILENAME, FNR, length(line)
                issues++
            }
            if (line !~ /^# - [a-z][a-z ]* section +- #$/) {
                printf "%s:%d: non-canonical TOML banner (expected `# - <name> section ... - #`): %s\n", FILENAME, FNR, line
                issues++
            } else {
                key = line
                sub(/^# - /, "", key)
                sub(/ +- #$/, "", key)
                if (key in seen_banner) {
                    printf "%s:%d: duplicate TOML section banner `%s` (first at line %d)\n", FILENAME, FNR, key, seen_banner[key]
                    issues++
                } else {
                    seen_banner[key] = FNR
                }
            }
        } else if (line ~ /^# -+ #$/) {
            banners++
            file_banners++
            if (length(line) != 90) {
                printf "%s:%d: TOML dashed banner length %d != 90\n", FILENAME, FNR, length(line)
                issues++
            }
        }
        next
    }

    # Check 90-col canonical Rust section / boundary banners
    if (line ~ /^\/\/ - .* - \/\/$/) {
        banners++
        file_banners++
        if (length(line) != 90) {
            printf "%s:%d: banner length %d != 90\n", FILENAME, FNR, length(line)
            issues++
        }
        if (expect_tests_banner && line !~ /^\/\/ - tests section +- \/\/$/) {
            printf "%s:%d: dashed divider is only allowed immediately around tests section\n", FILENAME, FNR
            issues++
            expect_tests_banner = 0
        }
        if (line !~ /^\/\/ - [a-z][a-z ]* section +- \/\/$/) {
            printf "%s:%d: non-canonical Rust banner (expected `// - <name> section ... - //`): %s\n", FILENAME, FNR, line
            issues++
        } else {
            key = line
            sub(/^\/\/ - /, "", key)
            sub(/ +- \/\/$/, "", key)
            if (key in seen_banner) {
                printf "%s:%d: duplicate Rust section banner `%s` (first at line %d)\n", FILENAME, FNR, key, seen_banner[key]
                issues++
            } else {
                seen_banner[key] = FNR
            }
        }
        if (line ~ /^\/\/ - tests section +- \/\/$/) {
            if (prev_line !~ /^\/\/ -+ \/\/$/ || length(prev_line) != 90) {
                printf "%s:%d: tests section banner must be preceded by 90-col dashed divider\n", FILENAME, FNR
                issues++
            }
            expect_tests_banner = 0
            expect_tests_close = 1
        }
        prev_line = line
        next
    }
    if (line ~ /^\/\/ -+ \/\/$/) {
        banners++
        file_banners++
        if (length(line) != 90) {
            printf "%s:%d: dashed banner length %d != 90\n", FILENAME, FNR, length(line)
            issues++
        }
        if (expect_tests_close) {
            expect_tests_close = 0
        } else {
            if (expect_tests_banner) {
                printf "%s:%d: consecutive dashed dividers (expected tests section banner)\n", FILENAME, FNR
                issues++
            }
            expect_tests_banner = 1
        }
        prev_line = line
        next
    }
    if (expect_tests_banner) {
        printf "%s:%d: dashed divider is only allowed immediately around tests section\n", FILENAME, FNR
        issues++
        expect_tests_banner = 0
    }
    if (expect_tests_close) {
        printf "%s:%d: tests section banner must be followed by 90-col dashed divider\n", FILENAME, FNR
        issues++
        expect_tests_close = 0
    }
    prev_line = line

    # Check symmetric 90-col UNSAFE banners
    if (line ~ /^[[:space:]]*\/\/ -+ UNSAFE -+ \/\/$/) {
        banners++
        file_banners++
        unsafe_banners++
        if (length(line) != 90) {
            printf "%s:%d: UNSAFE banner length %d != 90\n", FILENAME, FNR, length(line)
            issues++
        }
        tmp = line
        sub(/^[[:space:]]*\/\/ /, "", tmp)
        sub(/ \/\/$/, "", tmp)
        idx = index(tmp, " UNSAFE ")
        left_len = idx - 1
        right_len = length(tmp) - (idx + 7)
        if (left_len != right_len || left_len < 1) {
            printf "%s:%d: asymmetric UNSAFE banner (%d vs %d hyphens)\n", FILENAME, FNR, left_len, right_len
            issues++
        }
        if (!in_unsafe) {
            in_unsafe = 1
            unsafe_has_safety = 0
            expect_safety = 1
        } else {
            if (!unsafe_has_safety) {
                printf "%s:%d: UNSAFE block missing // SAFETY: comment\n", FILENAME, FNR
                issues++
            }
            in_unsafe = 0
            expect_safety = 0
        }
        next
    }

    if (expect_safety) {
        if (line ~ /^[[:space:]]*\/\/ SAFETY:/) {
            unsafe_has_safety = 1
            expect_safety = 0
        } else {
            printf "%s:%d: expected // SAFETY: immediately beneath opening UNSAFE banner\n", FILENAME, FNR
            issues++
            expect_safety = 0
        }
    }

    # Strip block comments, line comments, and double-quoted strings before scanning for unsafe
    code = line
    if (in_block_comment) {
        end_idx = index(code, "*/")
        if (end_idx == 0) {
            next
        }
        code = substr(code, end_idx + 2)
        in_block_comment = 0
    }
    while ((s_idx = index(code, "/*")) > 0) {
        rest = substr(code, s_idx + 2)
        e_idx = index(rest, "*/")
        if (e_idx == 0) {
            code = substr(code, 1, s_idx - 1)
            in_block_comment = 1
            break
        }
        code = substr(code, 1, s_idx - 1) substr(rest, e_idx + 2)
    }
    gsub(/"(\\.|[^"\\])*"/, "\"\"", code)
    sub(/\/\/.*$/, "", code)

    if (code ~ /(^|[^[:alnum:]_])unsafe[[:space:]]*(\{|fn([^[:alnum:]_]|$)|impl([^[:alnum:]_]|$)|trait([^[:alnum:]_]|$))/) {
        if (!in_unsafe) {
            printf "%s:%d: unsafe code outside UNSAFE banner\n", FILENAME, FNR
            issues++
        }
    }

    # Count uncommented #[trusted] attributes (TCB creep lock)
    t_code = code
    while (match(t_code, /#\[[[:space:]]*trusted[[:space:]]*\]/)) {
        trusted_count++
        t_code = substr(t_code, RSTART + RLENGTH)
    }
}
END {
    if (files > 0) {
        if (in_unsafe) {
            printf "%s: unclosed UNSAFE banner at EOF\n", prev_file
            issues++
        }
        if (expect_tests_banner || expect_tests_close) {
            printf "%s: incomplete tests section dashed box at EOF\n", prev_file
            issues++
        }
        if (file_banners == 0) {
            printf "%s: missing 90-column section banner\n", prev_file
            issues++
        }
    }
    if (trusted_count != expected_trusted) {
        printf "TCB drift: found %d #[trusted] attributes (expected %d)\n", trusted_count, expected_trusted
        issues++
    }
    printf "AUDITED %d Rust/TOML files, %d banners (%d UNSAFE, %d #[trusted]), %d issues\n", files, banners, unsafe_banners, trusted_count, issues
    exit (issues > 0 ? 1 : 0)
}
'

file_list=(
    "layer2_rust/Cargo.toml"
    "layer2_rust/host_audit/Cargo.toml"
    "layer2_rust/simd_arch/Cargo.toml"
    "layer2_rust/simd_lane/Cargo.toml"
    "opgraph/Cargo.toml"
    "scripts/export_mox_k/Cargo.toml"
    "layer2_rust/host_audit/src/lib.rs"
    "layer2_rust/simd_arch/src/lib.rs"
    "layer2_rust/simd_lane/src/lib.rs"
    "opgraph/src/lib.rs"
    "opgraph/src/bin/export_opgraph_flocq.rs"
    "opgraph/tests/opgraph_equiv.rs"
    "scripts/export_mox_k/src/main.rs"
)

awk "$awk_prog" "${file_list[@]}"

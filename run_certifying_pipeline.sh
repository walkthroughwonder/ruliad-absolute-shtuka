#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")" && pwd)"
LEAN_DIR="$ROOT_DIR/lean"
EXPECTED_THEOREM_COUNT=55

echo "=== [1/4] Building Lean 4.37.1 Library Cleanly ==="
cd "$LEAN_DIR"
~/.elan/bin/lake build RuliadShtuka

echo ""
echo "=== [2/4] Strict Escape-Hatch Scan Across ALL Lean Source Files ==="
python3 - "$LEAN_DIR" <<'PYEOF'
import re
import sys
from pathlib import Path

lean_dir = Path(sys.argv[1])
lean_files = sorted(
    list((lean_dir / "RuliadShtuka").glob("*.lean"))
    + [lean_dir / "RuliadShtuka.lean", lean_dir / "VerifyAxioms.lean"]
)

# Forbidden tokens outside comments/string literals (and also reject raw sorry/admit/native_decide anywhere in code)
def strip_comments_and_strings(src: str) -> str:
    out = []
    i, n = 0, len(src)
    block_depth = 0
    in_string = False
    while i < n:
        if block_depth > 0:
            if src[i:i+2] == "/-":
                block_depth += 1
                i += 2
            elif src[i:i+2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if src[i] == "\\" and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_string = False
                i += 1
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i:i+2] == "/-":
                block_depth += 1
                i += 2
            elif src[i:i+2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                in_string = True
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)

forbidden_patterns = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\baxiom\b", "axiom declaration"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bpartial\b", "partial"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"@\[\s*extern\b", "@[extern]"),
    (r"\bopaque\b", "opaque"),
]

violations = []
for f in lean_files:
    stripped = strip_comments_and_strings(f.read_text())
    for lineno, line in enumerate(stripped.splitlines(), 1):
        for pat, label in forbidden_patterns:
            if re.search(pat, line):
                violations.append(f"{f.name}:{lineno}: forbidden '{label}' in `{line.strip()}`")

if violations:
    print("FAIL: Escape-hatch scan detected violations:")
    for v in violations:
        print("  -", v)
    sys.exit(1)

print(f"PASS: Scanned {len(lean_files)} Lean files; 0 forbidden escape hatches (sorry/admit/axiom/native_decide/unsafe/partial/implemented_by/@[extern]/opaque).")
PYEOF

echo ""
echo "=== [3/4] Uncached Kernel Axiom Allowlist Audit (lake env lean VerifyAxioms.lean) ==="
AUDIT_LOG="$(mktemp)"
trap 'rm -f "$AUDIT_LOG"' EXIT
~/.elan/bin/lake env lean VerifyAxioms.lean 2>&1 | tee "$AUDIT_LOG"

python3 - "$AUDIT_LOG" "$EXPECTED_THEOREM_COUNT" <<'PYEOF'
import re
import sys
from pathlib import Path

log_text = Path(sys.argv[1]).read_text()
expected_count = int(sys.argv[2])

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Fail immediately on any warning or error in uncached Lean output
for line in log_text.splitlines():
    if re.search(r"\b(error|warning):", line):
        print(f"FAIL: Compiler diagnostic in uncached VerifyAxioms run: {line}")
        sys.exit(1)

# Join wrapped continuation lines (indented lines belonging to previous record)
records = []
for raw in log_text.splitlines():
    if not raw.strip():
        continue
    if raw[0].isspace() and records:
        records[-1] = records[-1] + " " + raw.strip()
    else:
        records.append(raw.strip())

# Strictly validate EVERY non-empty joined record (zero silently ignored lines!)
re_none = re.compile(r"^'([^']+)' does not depend on any axioms$")
re_deps = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
theorems = {}

for rec in records:
    m_none = re_none.match(rec)
    m_deps = re_deps.match(rec)
    if m_none:
        name = m_none.group(1)
        if name in theorems:
            print(f"FAIL: Duplicate theorem in VerifyAxioms.lean: {name}")
            sys.exit(1)
        theorems[name] = set()
    elif m_deps:
        name = m_deps.group(1)
        axs = {a.strip() for a in m_deps.group(2).split(",") if a.strip()}
        if name in theorems:
            print(f"FAIL: Duplicate theorem in VerifyAxioms.lean: {name}")
            sys.exit(1)
        bad = axs - ALLOWED_AXIOMS
        if bad:
            print(f"FAIL: Theorem '{name}' uses disallowed axiom(s): {sorted(bad)}")
            sys.exit(1)
        theorems[name] = axs
    else:
        print(f"FAIL: Unexpected non-matching output line from VerifyAxioms: {rec}")
        sys.exit(1)

if len(theorems) != expected_count:
    print(f"FAIL: Expected {expected_count} unique verified theorems, found {len(theorems)}.")
    sys.exit(1)

zero_ax = [k for k, v in theorems.items() if not v]
print(f"PASS: {len(theorems)}/{expected_count} unique theorems verified UNCACHED against strict allowlist {sorted(ALLOWED_AXIOMS)}.")
print(f"      Zero-axiom (pure MLTT) theorems ({len(zero_ax)}): {', '.join(zero_ax)}")
PYEOF

echo ""
echo "=== [4/4] Independent Python Computational Verification Suite ==="
cd "$ROOT_DIR"
python3 scripts/verify_ruliad_shtuka.py

echo ""
echo "=== CERTIFICATION COMPLETE: ALL 4 GATES PASSED ==="

#!/bin/sh
# Check the joined proof: the real Automerge sync code, samod's use of it, and the session theorems, in one crate.
# usage: join.sh [AUTOMERGE_VERUS_DIR]     (default: the Automerge fork next to this one, branch vl-join)
# Needs Verus (checked with 0.2026.12.06.d8ac11a, Rust 1.100.1) as `verus` or in $VERUS; about 5 minutes and 3 GB of memory.
set -e
here=$(cd "$(dirname "$0")" && pwd); am=${1:-$here/../../automerge--automerge/verus}
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT
python3 -I "$here/join.py" "$am" "$out"
"${VERUS:-verus}" --crate-type lib --triggers-mode silent "$out/lib.rs" 2>&1 | grep -E "^error|verification results"
python3 -I "$here/diff_orig.py" > /dev/null && echo "the copied functions differ from the originals only as written in expected_diff.txt"

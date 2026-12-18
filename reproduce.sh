#!/bin/sh
# Standard output is exactly the concatenation of the expected result files.
set -eu
cd "$(dirname "$0")"
export LC_ALL=C
mode=${1:-all}
case "$mode" in
    all|--lean-only|--js-only) ;;
    *) echo 'Usage: ./reproduce.sh [--lean-only|--js-only]' >&2; exit 2 ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/e1485.XXXXXXXX")
trap 'rm -f "$tmp/axioms.txt" "$tmp/symbolic.txt" "$tmp/finite.txt"; rmdir "$tmp"' EXIT
verify() {
    diff -u "$1.txt" "$tmp/$1.txt" >&2
    cat "$tmp/$1.txt"
    printf '%s.txt matched byte for byte.\n' "$1" >&2
}
if [ "$mode" != --js-only ]; then
    compiler=${LEAN_BIN:-lean}
    if ! command -v "$compiler" >/dev/null 2>&1; then
        echo 'Lean 4.15.0 required. Set LEAN_BIN to its executable path.' >&2
        exit 2
    fi
    "$compiler" --version | grep -F 'version 4.15.0,' >&2 || {
        echo 'Select Lean 4.15.0 or use the pinned lean-toolchain.' >&2
        exit 2
    }
    "$compiler" -DwarningAsError=true E1485.lean > "$tmp/axioms.txt" || {
        cat "$tmp/axioms.txt" >&2
        exit 1
    }
    if grep -q 'sorryAx' "$tmp/axioms.txt"; then
        echo 'An unfinished proof appears in the axiom report.' >&2
        exit 1
    fi
    verify axioms
fi
if [ "$mode" != --lean-only ]; then
    node_bin=$(./node-path.sh)
    "$node_bin" --version >&2
    for test_name in symbolic finite; do
        "$node_bin" "$test_name.js" > "$tmp/$test_name.txt"
        verify "$test_name"
    done
fi

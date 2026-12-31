#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# )); then echo 'Usage: bash scripts/check-all.sh' >&2; exit 2; fi
python3 -B scripts/check-release.py
step() { printf '\n== %s [%s]\n' "$*" "$(date -u +%FT%TZ)"; }

step "Core library"
lake build

cd mathlib
step "Bridge to Mathlib"
lake build

step "Axiom audit"
lake env lean TreeCalculusMathlib/AxiomAudit.lean

step "Names cited by the documents"
for f in ../docs/out/checker/check_names.lean \
         ../docs/out/for-disp/check_names.lean \
         ../docs/out/preprint/check_names.lean \
         ../docs/out/preprint-scheduling/check_names.lean \
         ../docs/out/synthesis/check_names.lean \
         ../docs/out/preprint-lob/check_names.lean \
         ../docs/out/preprint-inets/check_names.lean; do
  echo "$f"
  lake env lean "$f" > /dev/null
done

step "Claims index"
# CI receives the source without .git, so keep a copy to compare against.
snapshot="$(mktemp -d)"
trap 'rm -rf -- "$snapshot"' EXIT
cp -R ../index "$snapshot/index"
lake build ProofIndex
lake env lean ProofIndex/Export.lean
cd ..

step "Committed index is up to date"
diff -r "$snapshot/index" index
printf '\nModular integration checks passed.\n'

#!/usr/bin/env bash
# Run inside the source directory with pinned dependencies on LEAN_PATH.
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
for m in Base Topology Deck Cut Assembly Switch Star Pivot Digits Readout Packing Masks Blueprint Torsion Hidden Circuit Trace Inventory Geometry Rational Converse CellMatrix Threshold Bridge Sites Verify; do
  printf 'checking %s\n' "$m"
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
echo "PASS modules"

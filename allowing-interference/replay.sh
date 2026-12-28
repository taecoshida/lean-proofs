#!/usr/bin/env bash
# Run in a source-only checkout. Cached mathlib is sufficient.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
if [ -z "${MATHLIB_ROOT:-}" ]; then
  unset LEAN_PATH
  lake exe cache get
  MATHLIB_ROOT="$PWD/.lake/packages/mathlib"
  PACKAGES="$PWD/.lake/packages"
else
  PACKAGES="${PACKAGES:-$MATHLIB_ROOT/.lake/packages}"
fi
export LEAN_PATH="$MATHLIB_ROOT/.lake/build/lib/lean"
for i in "$PACKAGES"/*/.lake/build/lib/lean; do
  export LEAN_PATH="$LEAN_PATH:$i"
done
lean --version | grep -F '4.37.1'
D=$(mktemp -d)
echo "Isolated build: $D"
mkdir -p "$D/HomotopyTypes"
cp *.lean run "$D"
cp HomotopyTypes/Homology.lean "$D/HomotopyTypes"
cd "$D"
bash run HomotopyTypes/Homology Solution Counting Ratio TheoremT ZLogLog TopologyBridge \
  Chains LowDegree Families Estimate Asymptotic CountingResult Stars Nerve Carriers Transport \
  Tuples Simplices Uniform Geometry Compare SingularFrame Integral Quotients Fill Boxes Mesh \
  Universal Subdivision Small Polyhedron HomologyComparison Separation Recurrence Path Base \
  Geo Link Seq Signs Charge Zero Gates Cyclic Bridge Readout Build Audit
cat Audit.log
grep -q '^PASS:' Audit.log
if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler|uses .sorry.|error:|available: true' *.log HomotopyTypes/*.log; then exit 1; fi
echo 'Neon short proof PASS'

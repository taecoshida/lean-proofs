#!/usr/bin/env bash
# Rebuild one of the dependency trees, then replay the selected proofs.
set -euo pipefail
case "${1-}" in
  multi|kernel|seeds|shore) suite="$1" ;;
  *) echo "usage: bash verification/recheck-three.sh multi|kernel|seeds|shore" >&2; exit 2 ;;
esac
here=$(cd "$(dirname "$0")" && pwd)
(cd "$here/.." && sha256sum -c verification/SHA256SUMS --quiet)
# The build script leaves its private work directory in LEAN_PATH until EXIT.
# Both scripts live in verification/ and use the same repository root.
source "$here/$suite.sh"
lake env python3 "$here/recheck_three.py" "$suite"

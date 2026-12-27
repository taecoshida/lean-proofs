import AnotherColoring
import Lean.Util.FoldConsts

/-! Follow the constants of the proof term, including imported theorem bodies.
Inspect the whole reachable set in one traversal. -/
open Lean KSProbe KSProbe.BT KSProbe.BT.Independent

private partial def walkConstants (env : Environment) (n : Name) :
    StateM NameSet Unit := do
  if (← get).contains n then return
  modify fun s => s.insert n
  if let some c := env.find? n then
    for x in c.getUsedConstantsAsSet do
      walkConstants env x

set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let banned := #[``KSProbe.ht, ``KSProbe.vh, ``KSProbe.descent, ``KSProbe.height_claim,
    ``KSProbe.cosetGraph_isTree, ``KSProbe.arithmeticTree_coset, ``KSProbe.T1_full,
    ``KSProbe.BT.all_lift, ``KSProbe.BT.unit_integral, ``KSProbe.BT.matrixOf]
  let required := #[``KSProbe.BT.Independent.level, ``KSProbe.BT.Independent.prev,
    ``KSProbe.BT.Independent.val_le, ``KSProbe.BT.pgl_clear, ``KSProbe.BT.lift_exists]
  let rootName := ``KSProbe.BT.Independent.coloring_by_lattices
  let seen := ((walkConstants env rootName).run {}).2
  for n in banned do
    if seen.contains n then throwError "Unexpected dependency on {n}"
  for req in required do
    unless seen.contains req do throwError "Missing dependency on {req}"
  logInfo "Lattice proof dependency check passed."

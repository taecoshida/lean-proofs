import FirstSuccess
import Lean.Util.FoldConsts

/-! Follow the constants of the proof term, including imported theorem bodies.
Inspect the whole reachable set in one traversal. -/
open Lean KSProbe KSProbe.Search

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
  let core := ((walkConstants env ``KSProbe.Search.Rules.glue).run {}).2
  if core.contains ``Classical.choice then throwError "Choice in the recursion"
  let required := #[``KSProbe.Search.Rules.glue, ``KSProbe.Search.Orbits.tableAt,
    ``KSProbe.Search.Orbits.predecessor, ``KSProbe.Search.earliest,
    ``KSProbe.Search.nextColor, ``KSProbe.Search.first, ``KSProbe.Search.Frame.agree,
    ``KSProbe.Search.rules, ``KSProbe.Search.orbits]
  let seen := ((walkConstants env ``KSProbe.Search.direction_coloring).run {}).2
  for n in #[``KSProbe.prop_5_3, ``KSProbe.global_coloring,
      ``KSProbe.T1Statement_of_arithmeticTree, ``KSProbe.isKS_Gam_of_arithmeticTree] do
    if seen.contains n then throwError "Unexpected dependency on {n}"
  for req in required do
    unless seen.contains req do throwError "Missing dependency on {req}"
  logInfo "Verified the deterministic recursion and the direction proof."

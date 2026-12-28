import Build
import Lean
open Lean
namespace Inspection
partial def walk (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify fun s => s.insert n
  let some info := env.checked.get.find? n | return
  for v in info.type.getUsedConstants do walk env v
  match info with
  | .thmInfo i => for v in i.value.getUsedConstants do walk env v
  | .opaqueInfo i => for v in i.value.getUsedConstants do walk env v
  | .defnInfo i => for v in i.value.getUsedConstants do walk env v
  | .inductInfo i => for v in i.ctors do walk env v
  | _ => pure ()

def forbidden : List Name := [`HomotopyTypes.realize, `HomotopyTypes.realize_pos,
  `SimplicialRealization.realization,`SimplicialRealization.realization_all_dimensions,
  `SimplicialRealization.many_homology_groups,`SimplicialRealization.realization_many_blocks,
  `VertexCounting.realize_order, `VertexCounting.order_lower,`VertexCounting.h_lower,
  `VertexCounting.theorem_T,`VertexCounting.theorem_T_via_singular,
  `VertexCounting.paper_via_singular,`VertexCounting.paper_via_vietoris,`Short.via_v3]
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let deps := ((walk env ``N.neon).run {}).2
  logInfo m!"transitive constants: {deps.toArray.size}"
  for n in forbidden do
    if deps.contains n then throwError m!"Unexpected dependency {n}"
    logInfo m!"not used: {n}, available: {env.contains n}"
  for n in [``N.Frame.cyclic,``N.forward,``N.table,``N.Frame.chargeLink,``N.Frame.Null.all,
      ``Path.lists,``Interference.inject,``HomotopyTypes.homology_iso,
      ``VertexCounting.integral_comparison,``VertexCounting.dedekind_limit,``Short.countByOrder] do
    unless deps.contains n do throwError m!"missing expected dependency {n}"
    logInfo m!"used: {n}"
  let axs ← Lean.collectAxioms ``N.neon
  for ax in axs do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError m!"bad axiom {ax}"
  logInfo "PASS: checked proof term dependencies and axioms"
end Inspection
#print N.neon
#print axioms N.neon

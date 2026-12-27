import CosetLists
/-! Verify the local hypotheses and the two fixed-vertex properties
on the original coset graph. Adapted from the R1 tree proof by Tae Coshida. -/
namespace KSProbe.Search
open SimpleGraph
noncomputable section

theorem one_fixed (r : Gam) (hr : IsInvol r) : ∃ v : CV, r • v = v := by
  have A := arithmeticTree_coset
  obtain ⟨p,hp,_⟩ := A.tree.existsUnique_path rootV (r • rootV)
  obtain ⟨v,_,h⟩ := exists_fixed_on_path A.tree A.acts A.kinds A.pres hr.2 p hp
  exact ⟨v,h⟩

theorem common_fixed (r s : Gam) (hr : IsInvol r) (hs : IsInvol s) (comm : r*s = s*r) :
    ∃ v : CV, r ∈ St Gam v ∧ s ∈ St Gam v := by
  have A := arithmeticTree_coset
  obtain ⟨x,hx⟩ := one_fixed r hr
  have hy : r • s • x = s • x := by rw [smul_smul,comm,← smul_smul,hx]
  obtain ⟨p,hp,_⟩ := A.tree.existsUnique_path x (s • x)
  obtain ⟨v,hv,h⟩ := exists_fixed_on_path A.tree A.acts A.kinds A.pres hs.2 p hp
  exact ⟨v,lemma_3_8 A.tree A.acts hx hy p hp v hv,h⟩

def rules : Rules Gam CV where
  root := rootV
  depth := cosetGraph.dist rootV
  old := oldV
  adj := cosetGraph.Adj
  sym := fun h => h.symm
  rootOld := arithmeticTree_coset.root_old
  kinds := arithmeticTree_coset.kinds _ _
  zero := SimpleGraph.dist_self
  parentEx := fun _ h => exists_parent cosetGraph_isTree rootV h
  star := by
    intro x y w ne le hy hw r rx ry
    have ny : y ≠ rootV := by
      intro e
      rw [e,SimpleGraph.dist_self] at hw
      exact Nat.succ_ne_zero _ hw.symm
    have h : w = parent cosetGraph_isTree rootV y :=
      parent_unique cosetGraph_isTree rootV hy (adj_parent cosetGraph_isTree rootV ny)
        (by rw [hw]; exact Nat.lt_succ_self _) (by
          rw [dist_parent cosetGraph_isTree rootV ny]; exact Nat.lt_succ_self _)
    rw [h]
    exact lemma_5_2 cosetGraph_isTree arithmeticTree_coset.acts rootV ne le rx ry
  same := fun h a b => edgeGroup_eq arithmeticTree_coset.localData h a b
  initial := arithmeticTree_coset.localData.root_ks
  E1 := arithmeticTree_coset.localData.E1
  E2 := arithmeticTree_coset.localData.E2
  E3 := arithmeticTree_coset.localData.E3
  one := one_fixed
  two := fun r s hr hs _ h => common_fixed r s hr hs h

theorem enumerated [DecidableEq CV] [DecidablePred rules.old] [DecidableRel rules.adj]
    (e : ℕ → Gam × Bool) (he : Function.Surjective e) :
    IsKS (⊤ : Subgroup Gam) (read (rules.frame (orbits e he)) (rules.cover (orbits e he))) :=
  rules.glue _

theorem direction_coloring : T1Statement := by
  classical
  obtain ⟨e,he⟩ := listing_exists
  let f := read (rules.frame (orbits e he)) (rules.cover (orbits e he))
  have hf : IsKS (⊤ : Subgroup Gam) f := enumerated e he
  apply T1Statement_of_isKS_Gam
  refine ⟨fun r => if h : r ∈ Gam then f ⟨r,h⟩ else false,?_⟩
  intro r s hr hs ir is' ne comm
  have h := hf ⟨r,hr⟩ ⟨s,hs⟩ trivial trivial (isInvol_coe.mp ir) (isInvol_coe.mp is')
    (fun e => ne (congrArg Subtype.val e)) (Subtype.ext comm)
  simp only [hr,hs,Gam.mul_mem hr hs,dite_eq_left]
  exact h

end
end KSProbe.Search
#print axioms KSProbe.Search.one_fixed
#print axioms KSProbe.Search.common_fixed
#print axioms KSProbe.Search.rules
#print axioms KSProbe.Search.enumerated
#print axioms KSProbe.Search.direction_coloring

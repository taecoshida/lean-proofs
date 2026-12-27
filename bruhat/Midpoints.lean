import LatticeGraph
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


abbrev Edge := {S : Set Vertex // ∃ x y, nextTo x y ∧ S = {x,y}}
def ends (m : Mid) : Set Vertex := {x | cosetGraph.Adj (.inl (phi.symm x)) (.inr m)}

theorem ends_phi (a : Old) (m : Mid) :
    phi a ∈ ends m ↔ cosetGraph.Adj (.inl a) (.inr m) := by
  simp [ends]

theorem ends_mk (g : Gam) : ends (g:Mid) = {phi (g:Old),phi ((g*zG:Gam):Old)} := by
  ext x
  obtain ⟨a,rfl⟩ := phi.surjective x
  simp only [ends_phi,neighbors_mid,Set.mem_insert_iff,Set.mem_singleton_iff,Equiv.apply_eq_iff_eq]

def midpoint (m : Mid) : Edge := by
  refine ⟨ends m,?_⟩
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective m
  exact ⟨_,_,step g 0,ends_mk g⟩

theorem incident (m : Mid) (a : Old) :
    phi a ∈ (midpoint m).val ↔ cosetGraph.Adj (.inl a) (.inr m) := ends_phi a m

theorem midpoint_inj : Function.Injective midpoint := by
  intro m m' he
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective m
  have hc (a : Old) (ha : cosetGraph.Adj (.inl a) (.inr (g:Mid))) :
      cosetGraph.Adj (.inl a) (.inr m') := by
    apply (incident _ _).mp
    rw [← he]
    exact (incident _ _).mpr ha
  have h₁ := (neighbors_mid g (g:Old)).mpr (Or.inl rfl)
  have h₂ := (neighbors_mid g ((g*zG:Gam):Old)).mpr (Or.inr rfl)
  have h₁' := hc _ h₁
  have h₂' := hc _ h₂
  have a := Axes.adjacent h₁'
  have b := Axes.adjacent h₂'
  rw [vh_old] at a b
  rcases ht_z_cases g with h|h
  · exact Sum.inr.inj (lower_unique _ _ _ h₂ h₂' (by rw [vh_old,vh_mid];omega)
      (by rw [vh_old];omega))
  exact Sum.inr.inj (lower_unique _ _ _ h₁ h₁' (by rw [vh_old,vh_mid];omega)
    (by rw [vh_old];omega))

theorem midpoint_surj : Function.Surjective midpoint := by
  rintro ⟨S,x,y,hn,rfl⟩
  obtain ⟨a,rfl⟩ := phi.surjective x
  obtain ⟨b,rfl⟩ := phi.surjective y
  obtain ⟨hne,m,ha,hb⟩ := (neighbor_iff a b).mp hn
  refine ⟨m,Subtype.ext ?_⟩
  change ends m = {phi a,phi b}
  ext z
  obtain ⟨c,rfl⟩ := phi.surjective z
  simp only [ends_phi,Set.mem_insert_iff,Set.mem_singleton_iff,Equiv.apply_eq_iff_eq]
  refine ⟨fun hc => ?_,by rintro (rfl|rfl) <;> assumption⟩
  have h := arithmeticTree_coset.two (.inr m) (fun h => h) _ _ _ hc.symm ha.symm hb.symm
  rcases h with h|h|h
  · exact Or.inl (Sum.inl.inj h)
  · exact Or.inr (Sum.inl.inj h)
  exact (hne (Sum.inl.inj h.symm)).elim

def psi : Mid ≃ Edge := Equiv.ofBijective midpoint ⟨midpoint_inj,midpoint_surj⟩

#print axioms midpoint_inj
#print axioms midpoint_surj
end
end KSProbe.BT

import Valuation
/-! Return to matrices over the subring itself. The assignment extends to
all matrices, and its additivity requirements concern only projections. -/
open Matrix Finset
namespace KSProbe.Proj
noncomputable section
abbrev ZM := Matrix (Fin 3) (Fin 3) Z6
def embed : ZM →+* M := Z6.subtype.mapMatrix

theorem lift_good (A : ZM) (h : Aᵀ = A ∧ A*A = A) : Good (embed A) := by
  refine ⟨?_,by rw [← map_mul,h.2],fun i j => (A i j).property⟩
  change (A.map Z6.subtype)ᵀ = A.map Z6.subtype
  rw [← Matrix.transpose_map,h.1]

def Coloring :=
  ∃ c : ZM → Fin 2, c 0 = 0 ∧ c 1 = 1 ∧
    ∀ (ι : Type) (s : Finset ι) (A : ι → ZM),
    (∀ i ∈ s, (A i)ᵀ = A i ∧ A i * A i = A i) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i * A j = 0) →
    ((∑ i ∈ s, (c (A i)).val) = (c (∑ i ∈ s, A i)).val) ∧
    (∑ i ∈ s, (c (A i)).val) ≤ 1 ∧
    ((∑ i ∈ s, A i) = 1 → (∑ i ∈ s, (c (A i)).val) = 1)

theorem of_group (h : ∃ f, IsKS Gam f) : Coloring := by
  obtain ⟨f,hf⟩ := h
  let c := fun P : ZM => (⟨color f (embed P),Nat.lt_succ_of_le (bounded f _)⟩ : Fin 2)
  refine ⟨c,Fin.ext ?_,Fin.ext ?_,?_⟩
  · change color f (embed 0) = 0
    rw [map_zero,at_zero]
  · change color f (embed 1) = 1
    rw [map_one,at_one]
  intro ι s A g e
  have hv := (finite_sum hf s (fun i => embed (A i)) (fun i hi => lift_good _ (g i hi))
    (by intro i hi j hj hne; rw [← map_mul,e i hi j hj hne,map_zero])).2
  rw [← map_sum] at hv
  have ht : (∑ i ∈ s, (c (A i)).val) = (c (∑ i ∈ s, A i)).val := hv.symm
  refine ⟨ht,ht.le.trans (bounded f _),fun u => ?_⟩
  rw [ht,u]
  change color f (embed 1) = 1
  rw [map_one,at_one]
end
end KSProbe.Proj
#print axioms KSProbe.Proj.of_group

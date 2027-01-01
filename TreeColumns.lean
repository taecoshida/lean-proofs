module
public import ShapeCoker
@[expose] public section

open Finset HomotopyTypes Kalai Assembly VertexCost Nibble.Blocks
open scoped Classical
namespace PowerPack
noncomputable section
variable {m d k : ℕ} {J : Type} {q : Bool} {G : Type} [AddCommGroup G]


variable {T : Set (Finset (Fin (m+1)))}
abbrev Faces (T : Set (Finset (Fin (m+1)))) (d : ℕ) := FacesOf T (d+1)
def cols (T : Set (Finset (Fin (m+1)))) (d : ℕ) (i : Faces T d) : C m d :=
  ⟨i.val,col_iff.mpr i.property.2⟩

theorem col_eq (T : Set (Finset (Fin (m+1)))) (d : ℕ) :
    Nonempty (H T d ≃ₗ[ℤ] cok (cols T d)) := by
  refine ⟨Submodule.quotEquivOfEq _ _ (congrArg (Submodule.span ℤ) ?_)⟩
  ext x
  constructor
  · rintro ⟨F,h,hc,rfl⟩
    exact ⟨⟨F,h,hc⟩,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨i.val,i.property.1,i.property.2,rfl⟩

theorem boundary_zero (hT : IsComplex T) {z : Finset (Fin (m+1)) → ℤ}
    (hz : z ∈ chains T (d+1)) (hp : proj d (boundary z) = 0) : boundary z = 0 := by
  rw [cycle_eq (boundary_boundary z)]
  apply sum_eq_zero
  intro F hF
  have he : boundary z F = 0 := by
    by_contra hn
    have hc := ((topBoundary hT d ⟨z,hz⟩).property F hn).2
    exact hn (congrFun hp ⟨F,row_iff.mpr ⟨(mem_filter.mp hF).2,hc⟩⟩)
  rw [he,zero_smul]

theorem independent (ht : onVertices d T) (hr : RationalAcyclic T) :
    LinearIndependent ℤ (coords (cols T d)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro x hx
  let z := ∑ i : Faces T d, x i • cell i.val
  have hz : z ∈ chains T (d+1) := by
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    intro F hF
    have e : F = i.val := by by_contra hn; exact hF (by simp [cell,hn])
    exact e.symm ▸ i.property
  have he : proj d (boundary z) = 0 := by
    unfold z
    simp only [map_sum,map_smul]
    exact hx
  have hb := boundary_zero ht.1 hz he
  let f := fun F => (z F : ℚ)
  have hf : SupportedQ T (d+1) f := fun F hF => hz F (by unfold f at hF; exact_mod_cast hF)
  have hf' : qBoundary f = 0 := by
    funext F
    have hh := congrFun hb F
    simp only [boundary_apply,Pi.zero_apply] at hh
    simp only [qBoundary,f,Pi.zero_apply]
    exact_mod_cast hh
  obtain ⟨y,hy,ey⟩ := hr _ _ hf hf'
  have h0 : y = 0 := by
    funext F
    change y F = 0
    by_contra hn
    obtain ⟨h,hc⟩ := hy F hn
    have := ht.2.2.1 F h
    omega
  intro i
  have e : z i.val = x i := by
    unfold z
    rw [Finset.sum_apply,sum_eq_single i]
    · simp [cell]
    · intro j _ hn
      have hh : i.val ≠ j.val := fun h => hn (Subtype.ext h.symm)
      simp [cell,hh]
    simp
  have hh := congrFun ey i.val
  rw [h0] at hh
  simp [qBoundary,f,e] at hh
  exact_mod_cast hh.symm

#print axioms independent
end
end PowerPack

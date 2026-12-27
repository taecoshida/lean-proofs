import CompleteFamily
open HomotopyTypes Layers Finset Module Triangular
open scoped Classical
namespace SingleSlot
namespace Degrees
noncomputable section
variable {I X : Type} {d n k l : ℕ} {Y Z : Faces n} {e : Options n k I}


theorem finite_rank (A : Type) [AddCommGroup A] [Finite A] : finrank ℤ A = 0 := by
  apply finrank_eq_zero_of_rank_eq_zero
  by_contra! h
  obtain ⟨f,hf⟩ := by rwa [← Cardinal.one_le_iff_ne_zero,one_le_rank_iff] at h
  have : Finite ℤ := Finite.of_injective f hf
  exact not_finite ℤ

theorem top_rank (Z : Faces n) (d : ℕ) :
    finrank ℤ (chains Z (d+1)) = (tops d Z).card := by
  let f : chains Z (d+1) →ₗ[ℤ] (↥(tops d Z) → ℤ) :=
    { toFun := fun x F => x.val F.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    funext F
    by_contra hv
    exact hv (congrFun hx (⟨F,mem_tops.mpr (x.property F hv)⟩ : ↥(tops d Z)))
  have hs : Function.Surjective f := by
    intro w
    let z := fun F => if h : F ∈ tops d Z then w ⟨F,h⟩ else 0
    have hz : z ∈ chains Z (d+1) := by
      intro F h
      by_cases hF : F ∈ tops d Z
      · exact mem_tops.mp hF
      exact (h (by unfold z; rw [dite_eq_right hF])).elim
    refine ⟨⟨z,hz⟩,?_⟩
    funext F
    change z F.val = _
    unfold z; rw [dite_eq_left F.property]
  rw [(LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq,finrank_pi,Fintype.card_coe]

def topIso (hz : ∀ F ∈ Z, F.card ≤ d+1) :
    Homology Z (d+1) ≃ₗ[ℤ] cycles Z (d+1) := by
  apply Submodule.quotEquivOfEqBot
  rw [eq_bot_iff]
  rintro z ⟨x,hx,he⟩
  have hz' : x = 0 := by
    funext F
    by_contra h
    have hF := hx F h
    have := hz F hF.1
    omega
  rw [hz',map_zero] at he
  exact Subtype.ext he.symm
end
end Degrees
end SingleSlot
#print axioms SingleSlot.Degrees.top_rank

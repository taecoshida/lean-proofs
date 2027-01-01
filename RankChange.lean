module
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
@[expose] public section


/-! Rank loss without a chosen Smith form. We use right exactness and a
splitting of the torsion-free quotient over the integers. -/
open TensorProduct Module
namespace RankChange
noncomputable section
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
variable (K : Type) [Field K]

theorem ker_baseChange (f : A →ₗ[ℤ] B) :
    (f.range.mkQ.baseChange K).ker = (f.baseChange K).range := by
  ext x
  change (f.range.mkQ.baseChange K) x = 0 ↔ ∃ y, (f.baseChange K) y = x
  simp_rw [LinearMap.baseChange_eq_lTensor]
  change x ∈ (f.range.mkQ.lTensor K).ker ↔ x ∈ (f.lTensor K).range
  rw [lTensor_mkQ,LinearMap.lTensor_range K (g:=f)]

theorem rank_formula [Module.Finite ℤ B] (f : A →ₗ[ℤ] B) :
    finrank K (K ⊗[ℤ] (B ⧸ f.range)) + finrank K (f.baseChange K).range =
      finrank K (K ⊗[ℤ] B) := by
  have hs := LinearMap.baseChange_surjective K f.range.mkQ_surjective
  have h := (f.range.mkQ.baseChange K).finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr hs,finrank_top,ker_baseChange] at h

variable (A) [Module.Finite ℤ A]
abbrev Tor := Submodule.torsion ℤ A
abbrev TF := A ⧸ Tor A

theorem torsion_retract : ∃ r : A →ₗ[ℤ] Tor A, r.comp (Tor A).subtype = LinearMap.id := by
  let t := Tor A
  obtain ⟨s,hs⟩ := t.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr t.mkQ_surjective)
  let r := LinearMap.id (R:=ℤ) (M:=A) - s.comp t.mkQ
  have hr : ∀ x, r x ∈ t := by
    intro x
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply]
    change t.mkQ (x - s (t.mkQ x)) = 0
    rw [map_sub,← LinearMap.comp_apply,hs,LinearMap.id_apply,sub_self]
  refine ⟨r.codRestrict t hr,?_⟩
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change x.val - s (t.mkQ x.val) = x.val
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero t).mpr x.property, map_zero, sub_zero]

theorem dimension_split : finrank ℤ (TF A) + finrank K (K ⊗[ℤ] ↥(Tor A)) =
    finrank K (K ⊗[ℤ] A) := by
  obtain ⟨r,hr⟩ := torsion_retract A
  have hl : (r.baseChange K).comp ((Tor A).subtype.baseChange K) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp,hr,LinearMap.baseChange_id]
  have hi : Function.Injective ((Tor A).subtype.baseChange K) :=
    Function.LeftInverse.injective (g:=r.baseChange K) (fun x => DFunLike.congr_fun hl x)
  have h := rank_formula K (Tor A).subtype
  rw [Submodule.range_subtype,LinearMap.finrank_range_of_inj hi,Module.finrank_baseChange] at h
  exact h

end
end RankChange
#print axioms RankChange.dimension_split

module
public import SlotSmith
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Isomorphisms
@[expose] public section

/-! The single-slot cokernel and independence, including the empty slot. -/
namespace SingleSlot
open Matrix
noncomputable section
variable {r : ℕ} {a b : Fin r → ℕ}

theorem cancel {M : Mat r} (hu : IsUnit M.det) :
    Function.Injective M.mulVec := by
  intro x y h
  have hh := congrArg (fun v => M⁻¹ *ᵥ v) h
  simpa only [mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec] using hh

theorem ru (a b : Fin r → ℕ) : IsUnit (rows a b).det := by
  rw [upper]; exact isUnit_one
theorem cu (a b : Fin r → ℕ) : IsUnit (cols a b).det := by
  rw [lower]; exact (isUnit_one.neg).pow _

theorem changed (h : Interlaced a b) (x : K r → ℤ) (i : K r) :
    (rows a b *ᵥ (relation a b *ᵥ x)) i = (orders a i : ℤ) * (cols a b *ᵥ x) i := by
  rw [mulVec_mulVec,factor h,← mulVec_mulVec,diag,mulVec_diagonal]

theorem independent (h : Interlaced a b) (pos : ∀ i, 0 < a i) :
    Function.Injective (relation a b).mulVecLin := by
  intro x y e
  change relation a b *ᵥ x = relation a b *ᵥ y at e
  apply cancel (cu a b)
  funext i
  have hp : 0 < orders a i := by
    cases i using Fin.lastCases with
    | last => simp
    | cast j => simpa using pos j
  apply mul_left_cancel₀ (show (orders a i : ℤ) ≠ 0 by exact_mod_cast hp.ne')
  rw [← changed h,← changed h,e]

def residue (a b : Fin r → ℕ) : (K r → ℤ) →ₗ[ℤ] (∀ i, ZMod (a i)) :=
  AddMonoidHom.toIntLinearMap {
    toFun x := fun i => ((rows a b *ᵥ x) i.castSucc : ZMod (a i))
    map_zero' := by funext i; simp
    map_add' := by intro x y; funext i; simp [mulVec_add] }

theorem onto (a b : Fin r → ℕ) : Function.Surjective (residue a b) := by
  intro y
  let x : K r → ℤ := Fin.lastCases 0 (fun i => ((y i).cast : ℤ))
  refine ⟨(rows a b)⁻¹ *ᵥ x,?_⟩
  funext i
  change ((rows a b *ᵥ ((rows a b)⁻¹ *ᵥ x)) i.castSucc : ZMod (a i)) = y i
  rw [mulVec_mulVec,mul_nonsing_inv _ (ru a b),one_mulVec]
  simp only [x,Fin.lastCases_castSucc]
  exact ZMod.intCast_rightInverse _

theorem range (h : Interlaced a b) :
    (relation a b).mulVecLin.range = (residue a b).ker := by
  ext y
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨x,rfl⟩
    funext i
    change ((rows a b *ᵥ (relation a b *ᵥ x)) i.castSucc : ZMod (a i)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,changed h,before]
    exact dvd_mul_right _ _
  · intro e
    have hd (i : K r) : (orders a i : ℤ) ∣ (rows a b *ᵥ y) i := by
      cases i using Fin.lastCases with
      | last => simp
      | cast j =>
        rw [before]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun e j)
    choose z hz using hd
    refine ⟨(cols a b)⁻¹ *ᵥ z,?_⟩
    apply cancel (ru a b)
    funext i
    rw [mulVecLin_apply,changed h,mulVec_mulVec,mul_nonsing_inv _ (cu a b),one_mulVec,hz i]

def coker (h : Interlaced a b) :
    ((K r → ℤ) ⧸ (relation a b).mulVecLin.range) ≃+ (∀ i, ZMod (a i)) :=
  ((Submodule.quotEquivOfEq _ _ (range h)).trans
    (LinearMap.quotKerEquivOfSurjective _ (onto a b))).toAddEquiv
end
end SingleSlot
#print axioms SingleSlot.independent
#print axioms SingleSlot.coker

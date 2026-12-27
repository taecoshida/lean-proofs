import Distinct

/-! A simple root modulo p suffices after changing the scale at
one of the original roots. -/
open Polynomial Finset
namespace PteEleven.Lifting
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem affine_lift (F : ℤ[X]) (w b : ZMod p) (hw : w ≠ 0)
    (h : F.map (Int.castRingHom (ZMod p)) = X * C w - C b) :
    ∃ z : ℤ_[p], aeval z F = 0 := by
  let t : ℤ := (b/w).val
  let φ := Int.castRingHom (ZMod p)
  have ht : φ t = b/w := by simp [t,φ]
  have he (G : ℤ[X]) : ((G.eval t : ℤ) : ZMod p) = (G.map φ).eval (φ t) := by
    rw [eval_map,eval₂_at_apply]
    rfl
  have h0 : (p:ℤ) ∣ F.eval t := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,he F,show F.map φ = _ from h,ht]
    simp; rw [mul_comm,div_mul_cancel₀ _ hw,sub_self]
  have h1 : ¬ (p:ℤ) ∣ F.derivative.eval t := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,he F.derivative,← derivative_map,show F.map φ = _ from h]
    simp [hw]
  have ha (G : ℤ[X]) : aeval (t:ℤ_[p]) G = ((G.eval t:ℤ):ℤ_[p]) := by
    simp [aeval_def,eval₂_at_intCast]
  have hn : ‖((F.derivative.eval t:ℤ):ℤ_[p])‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt (fun hh =>
      h1 ((PadicInt.norm_int_lt_one_iff_dvd _).mp hh)))
  obtain ⟨z,hz,_⟩ := hensels_lemma (F:=F) (a:=(t:ℤ_[p])) (by
    rw [ha,ha,hn,one_pow]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr h0)
  exact ⟨z,hz⟩

theorem unit_product {I : Type} (s : Finset I) (u : I → ℤ) (l : I → ℕ)
    (hu : ∀ i ∈ s, ¬(p:ℤ) ∣ u i) (hl : ∀ i ∈ s, 0 < l i) (b : ℤ) :
    ∃ z : ℤ_[p], z * (∏ i ∈ s, ((u i:ℤ_[p]) + (p:ℤ_[p])^(l i)*z)) = (b:ℤ_[p]) := by
  let w : ZMod p := ∏ i ∈ s, (u i : ZMod p)
  have hw : w ≠ 0 := prod_ne_zero_iff.mpr fun i hi =>
    fun hz => hu i hi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
  let F : ℤ[X] := X * (∏ i ∈ s, (C (u i) + C ((p:ℤ)^(l i))*X)) - C b
  have h : F.map (Int.castRingHom (ZMod p)) = X * C w - C (b:ZMod p) := by
    simp only [F,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_prod,map_X,
      Polynomial.map_add,map_C,Int.coe_castRingHom,Int.cast_pow,Int.cast_natCast,ZMod.natCast_self]
    unfold w; rw [_root_.map_prod]
    congr 2
    apply prod_congr rfl
    intro i hi
    simp [(hl i hi).ne']
  obtain ⟨z,hz⟩ := affine_lift F w _ hw h
  refine ⟨z,?_⟩
  simpa [F,aeval_C,sub_eq_zero] using hz
end
end PteEleven.Lifting
#print axioms PteEleven.Lifting.affine_lift
#print axioms PteEleven.Lifting.unit_product

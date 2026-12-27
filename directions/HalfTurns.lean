import Reflection

/-! Recovering the unique half turn from a fixed rational direction. -/
open Matrix
namespace KSProbe.Axes
abbrev V := Fin 3 → ℚ
abbrev M := Matrix (Fin 3) (Fin 3) ℚ

variable {g : SO3}

theorem not_neg : (g.1 : M) ≠ -1 := by
  intro he
  have hd : g.1.det = 1 := (mem_specialOrthogonalGroup_iff.mp g.2).2
  rw [he,det_neg,det_one] at hd
  norm_num at hd

theorem trace_invol (h : IsInvol g) : g.1.trace = -1 := by
  have hh : g.1 * g.1 = 1 := congrArg Subtype.val h.2
  have h₁ : (1+g.1).det = 0 := by
    apply Proj.singular (B:=1-g.1) _ (sub_ne_zero.mpr (fun e => h.1 (Subtype.ext e.symm)))
    rw [add_mul,one_mul,mul_sub,mul_one,hh]
    abel
  have h₂ : (1-g.1).det = 0 := by
    apply Proj.singular (B:=g.1+1) _ (fun e => not_neg (eq_neg_of_add_eq_zero_left e))
    rw [sub_mul,one_mul,mul_add,mul_one,hh,add_comm]
    abel
  have hd : g.1.det = 1 := (mem_specialOrthogonalGroup_iff.mp g.2).2
  have ht := Proj.cubic g.1
  rw [h₁,h₂,hd] at ht
  linarith

theorem fixed (h : IsInvol g) : ∃ x : V, x ≠ 0 ∧ g.1 *ᵥ x = x := by
  have hn : g.1+1 ≠ 0 := fun e => not_neg (eq_neg_of_add_eq_zero_left e)
  have ha : ∃ u : V, (g.1+1) *ᵥ u ≠ 0 := by
    by_contra! hc
    exact hn (mulVec_injective (funext fun u => (hc u).trans (zero_mulVec u).symm))
  obtain ⟨u,hu⟩ := ha
  refine ⟨_,hu,?_⟩
  have hh : g.1 * g.1 = 1 := congrArg Subtype.val h.2
  rw [mulVec_mulVec,mul_add,hh,mul_one,add_comm]

theorem axis_turn (h : IsInvol g) {x : V} (hx : x ≠ 0) (he : g.1 *ᵥ x = x) :
    g = rot x hx := by
  have he' : x ᵥ* g.1 = x := by
    have hh := SO3.coe_inv g
    rw [eq_inv_of_mul_eq_one_right h.2 |>.symm] at hh
    rw [← mulVec_transpose,← hh,he]
  have h₁ : g.1 * rotM x = (2 / (x ⬝ᵥ x)) • vecMulVec x x - g.1 := by
    rw [rotM,mul_sub,Matrix.mul_smul,mul_vecMulVec,he,mul_one]
  have h₂ : rotM x * g.1 = (2 / (x ⬝ᵥ x)) • vecMulVec x x - g.1 := by
    rw [rotM,sub_mul,Matrix.smul_mul,vecMulVec_mul,he',one_mul]
  by_contra hn
  have ht := trace_invol (h.mul (rot_isInvol hx) hn (Subtype.ext (h₁.trans h₂.symm)))
  change (g.1 * rotM x).trace = -1 at ht
  rw [h₁,trace_sub,trace_smul,trace_vecMulVec,smul_eq_mul,
    div_mul_cancel₀ _ (dot_self_ne_zero hx),trace_invol h] at ht
  norm_num at ht

theorem rot_fixed {x : V} (hx : x ≠ 0) : (rotM x) *ᵥ x = x := by
  rw [rotM,sub_mulVec,smul_mulVec,vecMulVec_mulVec,one_mulVec]
  rw [show MulOpposite.op (x ⬝ᵥ x) • x = (x ⬝ᵥ x) • x by
    funext i; exact mul_comm (x i) _]
  rw [smul_smul,div_mul_cancel₀ _ (dot_self_ne_zero hx),two_smul,add_sub_cancel_right]

end KSProbe.Axes
#print axioms KSProbe.Axes.axis_turn
#print axioms KSProbe.Axes.fixed

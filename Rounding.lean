module
public import RoundBounds
@[expose] public section

open Finset Real
open scoped Classical
namespace Nibble
noncomputable section
variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {w : E → ℝ} {b : ℕ} {δ t : ℝ}


theorem tune (hb : 1 ≤ b) {ε : ℝ} (he : 0 < ε) :
    ∃ (t a : ℝ) (k : ℕ), 0 ≤ t ∧ 0 < a ∧
      1 - 2 * (ε/3) ≤ share b t k ∧ k * (factor b t * a) ≤ ε/3 := by
  let t := ε/3 / b
  have hbr : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have ht : 0 < t := by unfold t; positivity
  have hh : t * b = ε/3 := div_mul_cancel₀ _ hbr.ne'
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 3 by positivity)
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  let a := ε/3 / ((k+1:ℝ) * factor b t)
  have hf := factor_pos b t
  have ha : 0 < a := by unfold a; positivity
  refine ⟨t,a,k,ht.le,ha,?_,?_⟩
  · have hx := Real.add_one_le_exp (-(t*b))
    have hl := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hbr.le))
    have hy := mul_le_of_le_one_left (show 0 ≤ exp (-t)^k by positivity) hl
    unfold share
    linarith
  · have hz : ((k+1:ℝ)*factor b t) * a = ε/3 := mul_div_cancel₀ _ (by positivity)
    linarith [mul_pos hf ha]

/-- Small pair loads suffice to round a fractional matching, up to additive
    ε times the number of vertices. The threshold is independent of both types. -/
theorem rounding (hb : 1 ≤ b) {ε : ℝ} (he : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      {A : E → Finset V} {w : E → ℝ} {δ : ℝ}, δ ≤ δ₀ → Packing A w b δ →
      ∃ M, Matching A w M ∧ (∑ i, w i) - ε * Fintype.card V ≤ (M.card : ℝ) := by
  obtain ⟨t,a,k,ht,ha,hs,hk⟩ := tune hb he
  refine ⟨_,cutoff_pos b ht ha k,?_⟩
  intro V E _ _ _ _ A w δ hd h
  obtain ⟨M,hm,hl⟩ := h.rounds hb ht ha k hd
  refine ⟨M,hm,le_trans ?_ hl⟩
  have hW := sum_nonneg (s:=univ) (fun i _ => h.nonneg i)
  have hx := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  linarith [mul_le_mul_of_nonneg_right hs hW,mul_le_mul_of_nonneg_left (h.mass_le hb) he.le]

#print axioms rounding
end
end Nibble

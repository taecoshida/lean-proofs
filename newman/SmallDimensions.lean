import Iterated
/-! A fixed-dimension lower bound and the exceptional small dimensions. -/
open Real Filter Topology VertexCost Kalai HomotopyTypes
namespace Newman
noncomputable section
def lowerFactor (d : ℕ) := ((2*(d.factorial:ℝ))/log ((d:ℝ)+1)) ^ ((d:ℝ)⁻¹) / d

theorem lower_power {d n : ℕ} (hd : 2 ≤ d)
    (G : Type) [AddCommGroup G] [Finite G] (h : admits d G n) :
    (2*(d.factorial:ℝ)/log ((d:ℝ)+1)) * log (Nat.card G) ≤ (n:ℝ)^d := by
  obtain ⟨T,⟨_,_,_,F,_,he⟩,⟨e⟩⟩ := h
  have hn : d+1 ≤ n := by simpa only [he,Fintype.card_fin] using F.card_le_univ
  have : NeZero n := ⟨by omega⟩
  have hd' : 0 < d := by omega
  have hT := (torsion_square T d).2
  rw [Nat.card_congr e.toEquiv,Fintype.card_fin] at hT
  have h1 : (0:ℝ) < Nat.card G := by exact_mod_cast (Nat.card_pos (α:=G))
  have h2 := log_le_log (by positivity) hT
  rw [log_pow,log_pow,Nat.cast_ofNat] at h2
  have hl := log_pos (by exact_mod_cast (show 1 < d+1 by omega) : (1:ℝ)<d+1)
  have h3 : ((n-1).choose d:ℝ) ≤ (n:ℝ)^d / d.factorial := by
    refine le_trans ?_ (Nat.choose_le_pow_div d n)
    exact_mod_cast Nat.choose_le_choose d (Nat.sub_le n 1)
  have h4 := (le_div_iff₀ (by positivity : (0:ℝ)<d.factorial)).mp h3
  rw [div_mul_eq_mul_div,div_le_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) d.factorial),
    mul_le_mul_of_nonneg_right h4 hl.le]

theorem lower_ratio (q : Bool) {d : ℕ} (hd : 2 ≤ d) (G : GroupSample) :
    lowerFactor d ≤ naturalRatio q d G := by
  have hd' : 0 < d := by omega
  obtain ⟨ha,_,hle,_⟩ := minima G.carrier hd
  have h : ordinary d G.carrier ≤ cost q d G.carrier := by cases q <;> simp [cost,hle]
  have hl := log_pos (by exact_mod_cast (show 1 < d+1 by omega) : (1:ℝ)<d+1)
  let := Fintype.ofFinite G.carrier
  have hc : 1 < Nat.card G.carrier := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hp := log_pos (by exact_mod_cast hc : (1:ℝ)<Nat.card G.carrier)
  have hb := rpow_le_rpow (by positivity) (lower_power hd _ ha) (by positivity : 0 ≤ (d:ℝ)⁻¹)
  rw [mul_rpow (by positivity) hp.le,Real.pow_rpow_inv_natCast (by positivity) hd'.ne'] at hb
  rw [naturalRatio,lowerFactor,le_div_iff₀ (by positivity),← mul_assoc,
    div_mul_cancel₀ _ (by positivity : (d:ℝ)≠0)]
  exact hb.trans (Nat.cast_le.mpr h)

theorem upperLimit_lower (q : Bool) {d : ℕ} (hd : 2 ≤ d) :
    lowerFactor d ≤ upperLimit q d := by
  have := nonempty_order
  exact le_limsup_of_frequently_le (Eventually.of_forall (lower_ratio q hd)).frequently
    (uniform_order_bound q hd)

theorem log_six : log 6 < 1.8 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6^5/2^13)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
  norm_num at h
  linarith only [h,log_two_lt_d9]

theorem small {d : ℕ} (hd : 2 ≤ d) (hu : d ≤ 5) : target < lowerFactor d := by
  have hd' : 0 < d := by omega
  have hl := log_pos (by exact_mod_cast (show 1 < d+1 by omega) : (1:ℝ)<d+1)
  have h6 : log ((d:ℝ)+1) < 1.8 := lt_of_le_of_lt
    (log_le_log (by positivity) (by exact_mod_cast (show d+1 ≤ 6 by omega))) log_six
  apply lt_trans target_window.2
  rw [lowerFactor,lt_div_iff₀ (by positivity)]
  have h : (0.5308*d)^d < 2*(d.factorial:ℝ) / log ((d:ℝ)+1) := by
    rw [lt_div_iff₀ hl]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left h6 (by positivity)) ?_
    interval_cases d <;> norm_num [Nat.factorial]
  have hh := rpow_lt_rpow (by positivity) h (by positivity : 0 < (d:ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast (by positivity) hd'.ne'] at hh

theorem small_failure (q : Bool) {d : ℕ} (hd : 2 ≤ d) (hu : d ≤ 5) :
    target < upperLimit q d := (small hd hu).trans_le (upperLimit_lower q hd)
end
end Newman
#print axioms Newman.upperLimit_lower
#print axioms Newman.small_failure

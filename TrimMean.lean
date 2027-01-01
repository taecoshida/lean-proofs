module
public import Trim
@[expose] public section

open Finset Real
open scoped Classical
namespace Nibble
noncomputable section
variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {w : E → ℝ} {b : ℕ} {δ t : ℝ}

variable [Fintype V]

namespace Packing
variable (h : Packing A w b δ) (ht : 0 ≤ t)
include h ht
theorem excess_mean {a : ℝ} (ha : 0 < a) (hd : varianceFactor b t * δ ≤ a^2) (v : V) :
    avg A w t (fun x => excess A (raw A w b t x) v) ≤ a := by
  have hh (x : State V E) :
      2*a * excess A (raw A w b t x) v ≤ a^2 + residual A w b t v x ^ 2 := by
    have hv : load A w v * live A {v} x ≤ 1 := by
      rcases clear_zero_one (events A {v}) x with he|he <;> rw [live,he]
      · simp
      simpa using h.capacity v
    have he : load A (raw A w b t x) v - 1 ≤ residual A w b t v x :=
      sub_le_sub_left hv _
    unfold excess
    rcases le_total 0 (load A (raw A w b t x) v - 1) with he'|he'
    · rw [max_eq_right he']
      exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*a)).trans
        (by nlinarith [sq_nonneg (a-residual A w b t v x)])
    rw [max_eq_left he',mul_zero]
    positivity
  have hx := mono _ (h.nonneg_rate ht) hh
  rw [lin_mul,lin_add,const] at hx
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*a)
  change 2*a * avg A w t (fun x => excess A (raw A w b t x) v) ≤ a^2 + avg A w t _ at hx
  linarith [(h.variance ht v).trans hd]

theorem raw_mean :
    exp (-t) * (∑ i, w i) ≤ avg A w t (fun x => ∑ i, raw A w b t x i) := by
  rw [lin_sum,mul_sum]
  apply sum_le_sum
  intro i _
  simp only [raw,lin_mul]
  rw [← growth b t]
  exact (show _ = factor b t * (w i * exp (-(t*b))) by ring).trans_le
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.survives ht i)
      (h.nonneg i)) (factor_pos b t).le)

theorem retained {a : ℝ} (ha : 0 < a) (hd : varianceFactor b t * δ ≤ a^2) :
    exp (-t) * (∑ i, w i) - factor b t * a * Fintype.card V ≤
      avg A w t (fun x => ∑ i, trimmed A w b t x i) := by
  have e (x : State V E) := trim_cost (h.raw_nonneg t x) (fun v => h.raw_cap t v x)
  refine le_trans ?_ (mono _ (h.nonneg_rate ht) e)
  rw [lin_sub,lin_mul,lin_sum _ univ (fun v x => excess A (raw A w b t x) v)]
  apply sub_le_sub (h.raw_mean ht)
  have k := sum_le_sum (s:=univ) (fun v _ => h.excess_mean ht ha hd v)
  rw [sum_const,nsmul_eq_mul,card_univ] at k
  exact (mul_le_mul_of_nonneg_left k (factor_pos b t).le).trans_eq (by ring)

#print axioms retained
end Packing
end
end Nibble

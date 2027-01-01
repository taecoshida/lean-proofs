module
public import OneRound
@[expose] public section

open Finset Real
open scoped Classical
namespace Nibble
noncomputable section
variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {w : E → ℝ} {b : ℕ} {δ t : ℝ}


def cutoff (b : ℕ) (t a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => min (cutoff b t a k / factor b t) (a^2 / (varianceFactor b t + 1))

def share (b : ℕ) (t : ℝ) (k : ℕ) := exp (-(t*b)) * (1-exp (-t)^k)

variable {a : ℝ}
theorem vf (b : ℕ) (ht : 0 ≤ t) : 0 < varianceFactor b t + 1 := by
  unfold varianceFactor
  positivity

theorem cutoff_pos (b : ℕ) (ht : 0 ≤ t) (ha : 0 < a) (k : ℕ) : 0 < cutoff b t a k := by
  induction k with
  | zero => simp [cutoff]
  | succ k ih =>
    rw [cutoff]
    exact lt_min (div_pos ih (factor_pos b t)) (div_pos (by positivity) (vf b ht))

theorem share_mem (b : ℕ) (ht : 0 ≤ t) (k : ℕ) : 0 ≤ share b t k ∧ share b t k ≤ 1 := by
  have he := pow_le_one₀ (exp_pos (-t)).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)) (n:=k)
  have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (Nat.cast_nonneg (α:=ℝ) b)))
  exact ⟨mul_nonneg (exp_pos _).le (sub_nonneg.mpr he),
    (mul_le_of_le_one_right (exp_pos _).le (sub_le_self 1 (by positivity))).trans hh⟩

theorem share_gain (b : ℕ) (t : ℝ) (k : ℕ) :
    share b t (k+1) ≤ t * exp (-(t*b)) + share b t k * exp (-t) := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (exp_pos (-(t*b))).le
  simp only [share,pow_succ]
  linarith

namespace Packing
variable [Fintype V] (h : Packing A w b δ)
include h
theorem rounds (hb : 1 ≤ b) (ht : 0 ≤ t) (ha : 0 < a) (k : ℕ)
    (hd : δ ≤ cutoff b t a k) :
    ∃ M, Matching A w M ∧ share b t k * (∑ i, w i) -
      k * (factor b t * a * Fintype.card V) ≤ (M.card : ℝ) := by
  induction k generalizing w δ with
  | zero => exact ⟨∅,by simp [Matching],by simp [share]⟩
  | succ k ih =>
    rw [cutoff,le_min_iff] at hd
    have hs := share_mem b ht k
    have hn := (le_div_iff₀ (vf b ht)).mp hd.2
    obtain ⟨x,hx⟩ := h.gain ht hb ha (by linarith [h.pos]) hs.1 hs.2
    obtain ⟨M,hM,hm⟩ := ih (h.step t x)
      (by rw [mul_comm]; exact (le_div_iff₀ (factor_pos b t)).mp hd.1)
    obtain ⟨hc,he⟩ := h.join hb hM
    refine ⟨_,hc,?_⟩
    simp only [he,Nat.cast_add,Nat.cast_one]
    have ht' := mul_le_mul_of_nonneg_right (share_gain b t k)
      (sum_nonneg (s:=univ) (fun i _ => h.nonneg i))
    linarith
end Packing
#print axioms cutoff_pos
#print axioms Packing.rounds
end
end Nibble

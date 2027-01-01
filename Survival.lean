module
public import EventMass
@[expose] public section

open Finset Real
open scoped Classical
namespace Nibble
noncomputable section
variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {w : E → ℝ} {b : ℕ} {δ t : ℝ}

abbrev State (V E : Type) := (E ⊕ V) → Bool
def rates (A : E → Finset V) (w : E → ℝ) (t : ℝ) (j : E ⊕ V) := t * rate A w j
variable [Fintype V]
def live (A : E → Finset V) (s : Finset V) := clear (events A s)

def avg (A : E → Finset V) (w : E → ℝ) (t : ℝ) := mean (rates A w t)

theorem live_union (A : E → Finset V) (s u : Finset V) (x : State V E) :
    live A (s ∪ u) x = live A s x * live A u x := by
  rw [live,events_union,clear_union]
  rfl

theorem live_mean (A : E → Finset V) (w : E → ℝ) (t : ℝ) (s : Finset V) :
    avg A w t (live A s) = exp (-(t * cost A w s)) := by
  rw [avg,live,mean_clear,cost,mul_sum]
  rfl

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem exp_bound {a c z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (he : c-a ≤ z) :
    exp (-a) ≤ exp (-c) + z := by
  have hl : exp (-a) * (-(c-a)+1) ≤ exp (-c) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(c-a))) (exp_pos (-a)).le
    rw [← exp_add,show -a + -(c-a) = -c by ring] at h
    exact h
  have hm := mul_le_mul_of_nonneg_left he (exp_pos (-a)).le
  have hh := mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr ha)) hz
  linarith

namespace Packing
variable (h : Packing A w b δ) (ht : 0 ≤ t)
include h ht

omit [Fintype V] in
theorem nonneg_rate (j) : 0 ≤ rates A w t j := mul_nonneg ht (h.rate_nonneg j)

theorem survives (i : E) : exp (-(t*b)) ≤ avg A w t (live A (A i)) := by
  rw [live_mean]
  apply Real.exp_le_exp.mpr
  have hh := (h.bounds (A i)).2
  rw [h.size] at hh
  exact neg_le_neg (mul_le_mul_of_nonneg_left hh ht)

theorem joint (i j : E) (v : V) (hi : v ∈ A i) (hj : v ∈ A j) :
    avg A w t (fun x => live A (A i) x * live A (A j) x) ≤
      exp (-(t*(2*b-1))) + t * (((A i ∩ A j).card:ℝ)-1+4*b^2*δ) := by
  simp_rw [← live_union]
  rw [live_mean]
  have hc : ((A i ∪ A j).card:ℝ) + ((A i ∩ A j).card:ℝ) = 2*b := by
    exact_mod_cast (by rw [card_union_add_card_inter,h.size,h.size,two_mul] :
      (A i ∪ A j).card + (A i ∩ A j).card = 2*b)
  have h₀ : (1:ℝ) ≤ (A i ∩ A j).card := by
    exact_mod_cast (card_pos.mpr ⟨v,mem_inter.mpr ⟨hi,hj⟩⟩ : 1 ≤ (A i ∩ A j).card)
  have hδ := h.pos
  apply exp_bound (mul_nonneg ht (h.cost_pos _)) (mul_nonneg ht
    (add_nonneg (sub_nonneg.mpr h₀) (by positivity)))
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ ht
  have hc' : ((A i ∪ A j).card:ℝ)^2 ≤ 4*b^2 := by
    have hle : ((A i ∪ A j).card:ℝ) ≤ 2*b := by linarith
    nlinarith [pow_le_pow_left₀ (by positivity) hle 2]
  linarith [(h.bounds (A i ∪ A j)).1,mul_le_mul_of_nonneg_right hc' hδ]

end Packing
#print axioms Packing.joint
end
end Nibble

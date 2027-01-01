module
public import BlockProbability
@[expose] public section

open Finset Ordered Unpin PinnedSource Links MeasureTheory
open scoped Classical
namespace Renormalization
noncomputable section
variable {d t r j n : ℕ} {x y z : Site d} {η ξ : Config d}

/-- The two summands pay respectively for pairs of bad subboxes and for
the summable link error in the variance estimate. -/
def cost (d : ℕ) := (65:ℝ)^(2*d) * 64^(2*d+4) + 65^d * multiplier d * 4^(d+4)
def fee (d t : ℕ) := cost d * (t:ℝ)^(2*d+4)
def trigger (p : unitInterval) (B : Block d t) :=
  ∀ x, fee d t * (law d p).real (fail B x) ≤ 1

theorem cost_pos (d : ℕ) : 0 < cost d := by unfold cost multiplier; positivity
theorem fee_pos (d : ℕ) (ht : 1 ≤ t) : 0 < fee d t := by
  unfold fee
  have := cost_pos d
  positivity

theorem count_le (x : Site d) (ht : 1 ≤ t) {m : ℕ} (hm : m ≤ 32*t) :
    (#(box x m):ℝ) ≤ (65*(t:ℝ))^d := by
  exact_mod_cast (box_size x m).trans
    (Nat.pow_le_pow_left (show 2*m+1 ≤ 65*t by omega) d)

theorem amplify_cost (d : ℕ) (ht : 1 ≤ t) :
    fee d (64*t) * ((65*(t:ℝ))^d * (65*(t:ℝ))^d) ≤ fee d t * fee d t := by
  have h₁ : (65:ℝ)^(2*d) * 64^(2*d+4) ≤ cost d :=
    le_add_of_nonneg_right (by unfold multiplier; positivity)
  have h₂ : (t:ℝ)^(2*d) ≤ (t:ℝ)^(2*d+4) :=
    pow_le_pow_right₀ (by exact_mod_cast ht) (by omega)
  calc
    _ = fee d t * ((65:ℝ)^(2*d) * 64^(2*d+4) * (t:ℝ)^(2*d)) := by
      unfold fee
      push_cast
      rw [mul_pow,mul_pow]
      simp only [two_mul d,pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity)
      (cost_pos d).le) (fee_pos d ht).le

theorem link_cost (d : ℕ) (t : ℕ) :
    multiplier d * ((↑(4*t:ℕ):ℝ))^(d+4) * (65*(t:ℝ))^d ≤ fee d t := by
  have h : 65^d * multiplier d * 4^(d+4) ≤ cost d :=
    le_add_of_nonneg_left (by positivity)
  calc
    _ = 65^d * multiplier d * 4^(d+4) * (t:ℝ)^(2*d+4) := by
      push_cast
      rw [mul_pow,mul_pow]
      simp only [two_mul d,pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

variable (p : unitInterval) (B : Block d t)

theorem chance (ht : 1 ≤ t) (h : trigger p B) (x : Site d) :
    (law d p).real (fail B x) ≤ 1 / fee d t := by
  rw [le_div_iff₀ (fee_pos d ht),mul_comm]
  exact h x

def pair (u : Site d × Site d) :=
  if inside u.1 u.2 (2*t) then (∅ : Set (Config d)) else fail B u.1 ∩ fail B u.2

theorem amplify (hd : 2 ≤ d) (ht : 1 ≤ t) (h : trigger p B) :
    trigger p (liftBlock hd ht B) := by
  intro x
  let S := box x (32*t)
  have H : (law d p).real (fail (liftBlock hd ht B) x) ≤
      (#(S ×ˢ S):ℝ) * ((1 / fee d t) * (1 / fee d t)) := by
    apply failure_union p _ (pair B)
    · intro η e
      change ¬sparse B x η at e
      unfold sparse at e
      push Not at e
      obtain ⟨u,v,hu,hv,hgu,hgv,he⟩ := e
      refine ⟨(u,v),mem_product.mpr ⟨box_mem.mpr hu,box_mem.mpr hv⟩,?_⟩
      simp only [pair,ite_eq_right he]
      exact ⟨hgu,hgv⟩
    intro i _
    unfold pair
    split
    · rw [measureReal_empty]; exact mul_self_nonneg _
    next he =>
      rw [disjoint_failure p B he]
      exact mul_le_mul (chance p B ht h _) (chance p B ht h _) measureReal_nonneg
        (div_nonneg zero_le_one (fee_pos d ht).le)
  have ht' := (fee_pos d (show 1 ≤ 64*t by omega)).le
  refine (mul_le_mul_of_nonneg_left H ht').trans ?_
  rw [← mul_assoc,card_product,Nat.cast_mul]
  have hc : (#S:ℝ) ≤ (65*(t:ℝ))^d := count_le x ht le_rfl
  have hp := fee_pos d ht
  refine (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (mul_le_mul hc hc (by positivity) (by positivity)) ht').trans (amplify_cost d ht))
    (mul_self_nonneg _)).trans ?_
  field_simp
  exact le_rfl

theorem tower_trigger (hd : 2 ≤ d) (ht : 1 ≤ t) (h : trigger p B) (k : ℕ) :
    trigger p (tower hd ht B k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact amplify p _ hd (by have := extent_gt ht k; omega) ih

#print axioms tower_trigger
end
end Renormalization

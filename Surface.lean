module
public import SeedLaw
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Seeds
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p u : unitInterval}
open Density

def bulk (d r : ℕ) := #(box (0 : Site d) r)

theorem bulk_eq (d r : ℕ) : bulk d r = (2*r+1)^d := by
  unfold bulk box
  rw [card_image_of_injective]
  · simp
  intro a b he
  funext i
  apply Fin.ext
  have h := congrFun he i
  dsimp at h
  omega

theorem thin (d : ℕ) (hr : 1 ≤ r) :
    ∃ t : ℕ, 2*r ≤ t ∧ t+1 ≤ 3*r ∧ r * #(wind d t) ≤ 3^d * bulk d r := by
  have he (t : ℕ) : bulk d (t+1) = bulk d t + #(wind d t) := by
    have hs : box (0 : Site d) t ⊆ box 0 (t+1) := fun _ h =>
      box_mem.mpr (fun i => (box_mem.mp h i).trans (by omega))
    rw [wind,card_sdiff_of_subset hs,bulk,bulk]
    have := card_le_card hs; omega
  have hs (k : ℕ) : bulk d (2*r+k) = bulk d (2*r) + ∑ j ∈ range k, #(wind d (2*r+j)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [← Nat.add_assoc,he,ih,sum_range_succ,add_assoc]
  have hu : bulk d (2*r+r) ≤ 3^d * bulk d r := by
    rw [bulk_eq,bulk_eq,← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  by_contra! h
  have hh : (∑ _j ∈ range r, 3^d * bulk d r) < ∑ j ∈ range r, r * #(wind d (2*r+j)) := by
    apply sum_lt_sum_of_nonempty (by exact ⟨0,mem_range.mpr hr⟩)
    intro j hj
    have := mem_range.mp hj
    exact h _ (by omega) (by omega)
  rw [sum_const,card_range,smul_eq_mul,← mul_sum] at hh
  have hl := lt_of_mul_lt_mul_left' hh
  rw [hs] at hu
  omega

theorem cost_sum (d t r s : ℕ) (g : Fin (count d t) → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∑ x ∈ box (0 : Site d) r, ∑ i ∈ sites t x s, g i ≤
      (loadSize d s:ℝ) * ∑ i, g i := by
  simp only [sites,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  have hi : (box (0 : Site d) r).filter (fun x => inside (enumBox d t i) x s)
      ⊆ box (enumBox d t i) s := fun _ h => box_mem.mpr (Links.flip (mem_filter.mp h).2)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hi).trans (box_size _ _))) (hg i)

theorem bulk_cost (p : unitInterval) (hs : s ≤ r) (ht : 2*r ≤ t) (ht' : t+1 ≤ 3*r) :
    (bulk d r:ℝ)*((p:ℝ)^loadSize d s * risk d p s r) ≤ (loadSize d s:ℝ)*total p (score d t) := by
  have hb := cost_sum d t r s _ (charge_pos p (score_anti d t))
  refine le_trans ?_ hb
  have hh := sum_le_sum (s:=box (0 : Site d) r) fun x hx => risk_bound p (box_mem.mp hx) hs ht ht'
  rwa [sum_const,nsmul_eq_mul] at hh


end
end Seeds
#print axioms Seeds.bulk_cost

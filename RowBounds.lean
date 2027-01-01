module
public import PivotRank
public import MassBounds
@[expose] public section

/-! Rank from the row weights and an affine lower bound on the
column contributions. Restricting to selected rows is allowed. -/
open Finset
open scoped Classical
namespace Pivot
noncomputable section
variable {I J K : Type} [Field K] [Fintype J] (v : I → J → K) (R : Finset I)

def light (s : ℕ) := ∀ j, (inc v R j).card ≤ s
def live := ∀ i ∈ R, 0 < (supp v i).card

theorem swap (b : I → ℝ) :
    (∑ j, ∑ i ∈ inc v R j, b i) = ∑ i ∈ R, ((supp v i).card:ℝ) * b i := by
  unfold inc
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl

theorem incidence_count :
    (∑ j ∈ cols v R, ((inc v R j).card:ℝ)) = ∑ i ∈ R, ((supp v i).card:ℝ) := by
  have h := swap v R (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [← h]
  refine sum_subset (subset_univ _) (fun j _ hj => ?_)
  simp [not_nonempty_iff_eq_empty.mp (mt (mem_cols _).mpr hj)]

theorem total_cols : ∑ j ∈ cols v R, val v R j = total v R := by
  refine sum_subset (subset_univ _) (fun j _ hj => ?_)
  rw [val,not_nonempty_iff_eq_empty.mp (mt (mem_cols _).mpr hj),empty_mass]

variable {v R} {s : ℕ}
theorem row_estimate (h : overlap v) (hs : 0 < s) (hl : light v R s) (hr : live v R) :
    ∑ i ∈ R, g (weight v i) s ≤ rk v R := by
  refine le_trans ?_ (rank_pivots v h R)
  have hsum := sum_le_sum (s:=(univ : Finset J)) (fun j _ =>
    mass_average (weight v) (inc v R j) hs (hl j))
  rw [swap v R (fun i => f (weight v i) s / s)] at hsum
  refine le_trans (le_of_eq ?_) hsum
  refine sum_congr rfl (fun i hi => ?_)
  rw [g,← Nat.cast_succ,weight,Nat.succ_eq_add_one,Nat.sub_add_cancel (hr i hi),mul_div_assoc]

theorem affine_estimate (h : overlap v) (hl : light v R s)
    (a : ℕ) (hb : ∀ i ∈ R, weight v i ≤ a) (u b : ℝ)
    (hc : ∀ r : ℕ, 1 ≤ r → r ≤ s → u + b * r ≤ f a r) :
    u * (cols v R).card + b * (∑ i ∈ R, ((supp v i).card:ℝ)) ≤ rk v R := by
  refine le_trans ?_ (rank_pivots v h R)
  rw [← total_cols,← incidence_count,mul_sum,
    mul_comm u,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  exact (hc _ ((mem_cols v).mp hj).card_pos (hl j)).trans
    (mass_lower _ _ a (fun i hi => hb i ((mem_inc _).mp hi).1))

omit [Fintype J] in
theorem light_sub (hl : light v R s) {U : Finset I} (hu : U ⊆ R) : light v U s :=
  fun j => le_trans (card_le_card (filter_subset_filter _ hu)) (hl j)

end
end Pivot
#print axioms Pivot.row_estimate
#print axioms Pivot.affine_estimate

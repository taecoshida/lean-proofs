module
public import OpenSet
@[expose] public section

open Finset Ordered
open scoped Classical
namespace Unpin
noncomputable section
variable {n k d : ℕ} {U : Type} [Fintype U] {a : Fin n → Obs n Bool U} (p : unitInterval) (q : Prob U)


omit [Fintype U] in
theorem one_move (ha : ∀ i, bit (a i)) (f : Obs n Bool U) {W S : Finset (Fin n)}
    (x : State n Bool U) (hS : S ⊆ W) {j : Fin n} (hj : j ∈ W)
    (hg : a j (openedSet x S) = 1) :
    (f (openedSet x (insert j S)) - f (openedSet x S))^2 ≤ bill a f W x := by
  simp only [bill,Obs,Finset.sum_apply]
  refine le_trans ?_ (single_le_sum (f:=fun T =>
    ∑ i ∈ W, (a i * changeCost f i) (openedSet x T))
    (fun _ _ => sum_nonneg fun _ _ => price_pos ha _ _ _) (mem_powerset.mpr hS))
  refine le_trans ?_ (single_le_sum (f:=fun i => (a i * changeCost f i) (openedSet x S))
    (fun _ _ => price_pos ha _ _ _) hj)
  rw [Pi.mul_apply,hg,one_mul,opened_insert]
  exact le_rfl

omit [Fintype U] in
theorem to_full (ha : ∀ i, bit (a i)) (f : Obs n Bool U) {W : Finset (Fin n)}
    {x : State n Bool U} (h : reaches a x W) (t : ℕ) {S : Finset (Fin n)}
    (hS : S ⊆ W) (ht : W.card ≤ S.card + t) :
    (f (openedSet x W) - f (openedSet x S))^2 ≤ 4^t * bill a f W x := by
  have hb := bill_pos ha f W x
  induction t generalizing S with
  | zero =>
    rw [eq_of_subset_of_card_le hS (by omega),sub_self,zero_pow (by decide)]
    exact mul_nonneg (by norm_num) hb
  | succ t ih =>
    by_cases he : S = W
    · rw [he,sub_self,zero_pow (by decide)]
      exact mul_nonneg (by positivity) hb
    obtain ⟨j,hj,hj',hg⟩ := h S (Finset.ssubset_iff_subset_ne.mpr ⟨hS,he⟩)
    have hl := ih (insert_subset hj hS) (by rw [card_insert_of_notMem hj']; omega)
    have hr := (one_move ha f x hS hj hg).trans
      (le_mul_of_one_le_left hb (one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num) (n:=t)))
    rw [pow_succ (4:ℝ)]
    linarith only [hl,hr,sq_nonneg (f (openedSet x W) -
      2*f (openedSet x (insert j S)) + f (openedSet x S))]

omit [Fintype U] in
theorem accessible (ha : ∀ i, bit (a i)) (f : Obs n Bool U) {W : Finset (Fin n)}
    {x : State n Bool U} (h : reaches a x W) {V : ℕ} (hv : W.card ≤ V)
    {i : Fin n} (hi : i ∈ W) :
    changeCost f i x ≤ 4^(V+1) * bill a f W x := by
  have hl := to_full ha f h V (empty_subset W) (by omega)
  have hr := to_full ha f h V (singleton_subset_iff.mpr hi) (by omega)
  rw [opened_empty] at hl
  rw [← insert_empty_eq,opened_insert,opened_empty] at hr
  rw [changeCost,pow_succ (4:ℝ)]
  linarith only [hl,hr,sq_nonneg (2*f (openedSet x W) - f x - f (change x i true))]

#print axioms to_full
#print axioms accessible
end
end Unpin

module
public import InfiniteTransfer
@[expose] public section

open Finset Ordered
open scoped Classical
namespace Unpin
noncomputable section
variable {n k d : ℕ} {U : Type} [Fintype U] {a : Fin n → Obs n Bool U} (p : unitInterval) (q : Prob U)


def restricted (k : ℕ) (f : Obs n Bool U) : Obs n Bool U := fun x => f (force x k)

def error (k : ℕ) (f : Obs n Bool U) : Obs n Bool U := fun x => (f x - f (force x k))^2

omit [Fintype U] in
theorem force_val (x : State n Bool U) (k : ℕ) (j : Fin n) :
    (force x k).1 j = if j.val < k then true else x.1 j := by
  by_cases h : j.val < k
  · rw [ite_eq_left h,opened x j k h]
  rw [ite_eq_right h]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [force]
    split
    next hk =>
      have hne : j ≠ (⟨k,hk⟩ : Fin n) := by intro e; have : j.val = k := congrArg Fin.val e;omega
      simp only [change,Function.update_of_ne hne]
      exact ih (by omega)
    exact ih (by omega)

omit [Fintype U] in
theorem force_aux (x : State n Bool U) (k : ℕ) : (force x k).2 = x.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [force]
    split <;> exact ih

omit [Fintype U] in
theorem comm (x : State n Bool U) (b : Bool) {i : Fin n} (hi : k ≤ i.val) :
    force (change x i b) k = change (force x k) i b := by
  refine Prod.ext (funext ?_) (by simp [change,force_aux])
  intro j
  by_cases he : j = i
  · subst j; simp [force_val,change,hi.not_gt]
  rw [force_val,change,change]
  simp only [Function.update_of_ne he,force_val]

omit [Fintype U] in
theorem ignore (x : State n Bool U) (b : Bool) {i : Fin n} (hi : i.val < k) :
    force (change x i b) k = force x k := by
  refine Prod.ext (funext ?_) (by simp [change,force_aux])
  intro j
  by_cases he : j = i
  · subst j; simp [force_val,hi]
  simp only [force_val,change,Function.update_of_ne he]

omit [Fintype U] in
theorem local_pos (i : Fin n) (f : Obs n Bool U) (x) :
    0 ≤ localVar (iid n p) i f x := by
  rw [bernoulli_variance]
  exact mul_nonneg (mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2)) (sq_nonneg _)

theorem restricted_energy (ha : ∀ i, bit (a i)) (k : ℕ) (f : Obs n Bool U) :
    (p:ℝ)^k * energy (iid n p) q (fun i => restricted k (a i)) (restricted k f) ≤
    energy (iid n p) q a f := by
  rw [energy,energy,mul_sum]
  apply sum_le_sum
  intro i _
  have hn (x) : 0 ≤ (a i * localVar (iid n p) i f) x := by
    apply mul_nonneg _ (local_pos p i f x)
    rcases ha i x with h|h <;> simp [h]
  refine le_trans ?_ (force_cost p q k _ hn)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg p.property.1 _)
  apply mono
  intro x
  by_cases hi : k ≤ i.val
  · simp only [Pi.mul_apply,bernoulli_variance,restricted,comm _ _ hi,le_refl]
  have h : localVar (iid n p) i (restricted k f) x = 0 := by
    simp [bernoulli_variance,restricted,ignore _ _ (lt_of_not_ge hi)]
  rw [Pi.mul_apply,h,mul_zero]
  exact hn _

#print axioms restricted_energy
end
end Unpin

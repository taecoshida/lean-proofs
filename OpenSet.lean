module
public import PrefixCost
@[expose] public section

open Finset Ordered
open scoped Classical
namespace Unpin
noncomputable section
variable {n k d : ℕ} {U : Type} [Fintype U] {a : Fin n → Obs n Bool U} (p : unitInterval) (q : Prob U)


def openedSet (x : State n Bool U) (S : Finset (Fin n)) : State n Bool U :=
  (fun i => if i ∈ S then true else x.1 i,x.2)

omit [Fintype U] in
@[simp] theorem opened_empty (x : State n Bool U) : openedSet x ∅ = x := by
  simp [openedSet]

omit [Fintype U] in
theorem opened_insert (x : State n Bool U) (S : Finset (Fin n)) (i : Fin n) :
    openedSet x (insert i S) = change (openedSet x S) i true := by
  refine Prod.ext (funext ?_) rfl
  intro j
  by_cases he : j = i <;> simp [openedSet,change,he]

theorem opened_cost (S : Finset (Fin n)) (g : Obs n Bool U) (hg : ∀ x, 0 ≤ g x) :
    (p:ℝ)^S.card * E (iid n p) q (fun x => g (openedSet x S)) ≤ E (iid n p) q g := by
  induction S using Finset.induction_on generalizing g with
  | empty => simp
  | @insert i S hi ih =>
    let u := fun x => g (change x i true)
    have hl := ih u (fun _ => hg _)
    have hm : (p:ℝ) * E (iid n p) q u ≤ E (iid n p) q g := by
      change (p:ℝ) • E (iid n p) q u ≤ _
      rw [← map_smul,← station _ _ i g]
      apply mono
      intro x
      rw [Pi.smul_apply,smul_eq_mul,binary_avg]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr p.property.2) (hg _))
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    simp only [opened_insert]
    exact (mul_le_mul_of_nonneg_left hl p.property.1).trans hm

theorem weighted (i : Fin n) (g : Obs n Bool U) (hg : blind i g) (f : Obs n Bool U) :
    E (iid n p) q (g * localVar (iid n p) i f) =
      (p:ℝ) * E (iid n p) q (g * changeCost f i) := by
  rw [← avg_cost,mul_smul_comm,map_smul,extract _ _ hg,smul_eq_mul]

def reaches (a : Fin n → Obs n Bool U) (x : State n Bool U) (W : Finset (Fin n)) :=
  ∀ S ⊂ W, ∃ j ∈ W, j ∉ S ∧ a j (openedSet x S) = 1

def bill (a : Fin n → Obs n Bool U) (f : Obs n Bool U) (W : Finset (Fin n)) : Obs n Bool U :=
  ∑ S ∈ W.powerset, ∑ j ∈ W, fun x => (a j * changeCost f j) (openedSet x S)

omit [Fintype U] in
theorem price_pos (ha : ∀ i, bit (a i)) (f : Obs n Bool U) (i : Fin n) (x) :
    0 ≤ (a i * changeCost f i) x := by
  rw [Pi.mul_apply]
  exact mul_nonneg (by rcases ha i x with h|h <;> simp [h]) (sq_nonneg _)

omit [Fintype U] in
theorem bill_pos (ha : ∀ i, bit (a i)) (f : Obs n Bool U) (W : Finset (Fin n)) (x) :
    0 ≤ bill a f W x := by
  simp only [bill,Obs,Finset.sum_apply]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => price_pos ha _ _ _

#print axioms opened_cost
#print axioms weighted
end
end Unpin

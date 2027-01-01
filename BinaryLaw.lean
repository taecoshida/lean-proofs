module
public import OrderedBound
@[expose] public section

/-! Specialization to iid Bernoulli(p) sites and the cost of forcing
an initial segment to be open. -/
open Finset
namespace Ordered
noncomputable section
variable {n : ℕ} {U : Type}
def bern (p : unitInterval) : Prob Bool where
  w b := if b then p.val else 1-p.val
  pos b := by cases b; exact sub_nonneg.mpr p.property.2; exact p.property.1
  norm := by simp

abbrev iid (n : ℕ) (p : unitInterval) (_ : Fin n) := bern p

def force (x : State n Bool U) : ℕ → State n Bool U
  | 0 => x
  | r+1 => if h : r < n then change (force x r) ⟨r,h⟩ true else force x r

theorem force_next (x : State n Bool U) (i : Fin n) :
    force x (i.val+1) = change (force x i.val) i true := by rw [force,dite_eq_left i.isLt]

theorem opened (x : State n Bool U) (i : Fin n) (r : ℕ) (h : i.val < r) :
    (force x r).1 i = true := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases he : r = i.val
    · rw [he,force_next]; simp [change]
    rw [force]
    split
    next h' =>
      have hne : i ≠ (⟨r,h'⟩ : Fin n) := by intro e; exact he (congrArg Fin.val e.symm)
      simp only [change,Function.update_of_ne hne]
      exact ih (by omega)
    exact ih (by omega)

variable (p : unitInterval)
theorem binary_avg (i : Fin n) (g : Obs n Bool U) (x) :
    avg (iid n p) i g x = (p:ℝ) * g (change x i true) + (1-p) * g (change x i false) := by
  simp [avg_apply,iid,bern]

theorem bernoulli_variance (i : Fin n) (f : Obs n Bool U) (x) :
    localVar (iid n p) i f x =
      (p:ℝ)*(1-p)*(f (change x i true) - f (change x i false))^2 := by
  simp only [localVar,binary_avg,Pi.mul_apply,Pi.sub_apply,change,Function.update_idem]
  ring

def changeCost (f : Obs n Bool U) (i : Fin n) : Obs n Bool U :=
  fun x => (f (change x i true) - f x)^2

theorem avg_cost (f : Obs n Bool U) (i : Fin n) :
    (p:ℝ) • avg (iid n p) i (changeCost f i) = localVar (iid n p) i f := by
  funext x
  simp only [Pi.smul_apply,smul_eq_mul,binary_avg,changeCost,bernoulli_variance,
    change,Function.update_idem]
  ring

variable [Fintype U] (q : Prob U)

theorem force_cost (r : ℕ) (g : Obs n Bool U) (hg : ∀ x, 0 ≤ g x) :
    (p:ℝ)^r * E (iid n p) q (fun x => g (force x r)) ≤ E (iid n p) q g := by
  induction r generalizing g with
  | zero => rw [pow_zero,one_mul];exact le_rfl
  | succ r ih =>
    by_cases hr : r < n
    · let i : Fin n := ⟨r,hr⟩
      let u := fun x => g (change x i true)
      have hl := ih u (fun _ => hg _)
      have hm : (p:ℝ) * E (iid n p) q u ≤ E (iid n p) q g := by
        change (p:ℝ) • E (iid n p) q u ≤ _
        rw [← map_smul,← station _ _ i g]
        apply mono
        intro x
        rw [Pi.smul_apply,smul_eq_mul,binary_avg]
        exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr p.property.2) (hg _))
      rw [pow_succ',mul_assoc]
      simp only [force,dite_eq_left hr]
      exact (mul_le_mul_of_nonneg_left hl p.property.1).trans hm
    have he : 0 ≤ E (iid n p) q g := pos _ _ hg
    rw [pow_succ',mul_assoc]
    simp only [force,dite_eq_right hr]
    exact (mul_le_mul_of_nonneg_left (ih g hg) p.property.1).trans
      (mul_le_of_le_one_left he p.property.2)
end
end Ordered
#print axioms Ordered.bernoulli_variance
#print axioms Ordered.force_cost

module
public import Merger
@[expose] public section

open Finset Ordered PinnedSource BoxTransfer
open scoped Classical
namespace Density
noncomputable section
variable {d n r : ℕ} {p q u : unitInterval}
abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Fn (n : ℕ) := Bits n → ℝ

def mu (p : unitInterval) (f : Fn n) := E (iid n p) point (fun x => f x.1)
def prepend (b : Bool) (x : Bits n) : Bits (n+1) := Fin.cons b x
def part (b : Bool) (f : Fn (n+1)) : Fn n := fun x => f (prepend b x)
def overlay (y x : Bits n) : Bits n := fun i => x i || y i
def forced (f : Fn n) (y : Bits n) : Fn n := fun x => f (overlay y x)

theorem expand (p : unitInterval) (f : Fn n) :
    mu p f = ∑ x : Bits n, (∏ i, (bern p).w (x i)) * f x := by
  simp [mu,E_apply,Fintype.sum_prod_type,mass,iid,point]

@[simp] theorem fixed (p : unitInterval) (c : ℝ) : mu p (fun _ : Bits n => c) = c :=
  Ordered.const (iid n p) point c

theorem add (p : unitInterval) (f g : Fn n) :
    mu p (fun x => f x + g x) = mu p f + mu p g := by simp only [expand,mul_add,sum_add_distrib]

theorem sub (p : unitInterval) (f g : Fn n) :
    mu p (fun x => f x - g x) = mu p f - mu p g := by simp only [expand,mul_sub,sum_sub_distrib]

theorem scale (p : unitInterval) (c : ℝ) (f : Fn n) :
    mu p (fun x => c * f x) = c * mu p f := by
  simp only [expand,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem monotone (p : unitInterval) {f g : Fn n} (h : ∀ x, f x ≤ g x) : mu p f ≤ mu p g :=
  Ordered.mono (iid n p) point (fun x => h x.1)

theorem jensen (p : unitInterval) (f : Fn n) : (mu p f)^2 ≤ mu p (fun x => (f x)^2) := by
  have h := Ordered.cauchy (iid n p) point (fun _ => 1) (fun x => f x.1)
  simp only [show (fun _ : State n Bool Unit => (1:ℝ)) = 1 from rfl,
    one_mul,show E (iid n p) point 1 = 1 from Ordered.const _ _ _,sq] at h
  simp only [sq]
  exact h

theorem sum_step (p : unitInterval) (f : Fn (n+1)) :
    mu p f = (p:ℝ)*mu p (part true f) + (1-p)*mu p (part false f) := by
  simp only [expand]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),Fintype.sum_prod_type,
      Fintype.sum_bool]
  simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    part,prepend,bern,ite_true,Bool.false_eq_true,ite_false,mul_sum,mul_assoc]

theorem split_step (p : unitInterval) (f : Fn (n+1)) :
    mu p f = (p:ℝ)*mu p (fun x => f (prepend true x)) +
      (1-p)*mu p (fun x => f (prepend false x)) := sum_step p f

theorem single (p : unitInterval) (f : Fn 0) : mu p f = f (fun _ => false) := by
  rw [show f = fun _ => f (fun _ => false) from funext fun _ => congrArg f
      (Subsingleton.elim _ _)]
  exact fixed _ _
end
end Density
#print axioms Density.sum_step

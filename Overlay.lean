module
public import FiniteMean
@[expose] public section

open Finset Ordered PinnedSource BoxTransfer
open scoped Classical
namespace Density
noncomputable section
variable {d n r : ℕ} {p q u : unitInterval}

def mix (p q u : unitInterval) : Prop := (1-(u:ℝ)) = (1-p)*(1-q)

theorem sprinkle (hle : (p:ℝ) ≤ u) (hu : (u:ℝ) < 1) : ∃ q, mix p q u := by
  have h : 0 < 1 - (p:ℝ) := by linarith
  refine ⟨⟨((u:ℝ)-p)/(1-p),div_nonneg (sub_nonneg.mpr hle) h.le,
    (div_le_one h).mpr (by linarith)⟩,?_⟩
  change 1-(u:ℝ) = (1-p)*(1-((u:ℝ)-p)/(1-p))
  rw [mul_sub,mul_one,mul_div_cancel₀ _ h.ne']
  ring

theorem combine (h : mix p q u) (a b : ℝ) :
    (q:ℝ) * ((p:ℝ)*a+(1-p)*a) + (1-q)*((p:ℝ)*a+(1-p)*b) =
    (u:ℝ)*a+(1-u)*b := by
  unfold mix at h
  linear_combination (a-b)*h

theorem part_forced (b c : Bool) (f : Fn (n+1)) (y : Bits n) :
    part b (forced f (prepend c y)) = forced (part (b || c) f) y := by
  funext x
  change f (overlay _ _) = f (prepend _ _)
  congr 1
  funext i
  cases i using Fin.cases <;> simp [overlay,prepend]

theorem total_mean (h : mix p q u) (f : Fn n) :
    mu q (fun y => mu p (forced f y)) = mu u f := by
  induction n with
  | zero =>
    rw [single,single,single]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [split_step q,sum_step u]
    simp only [sum_step p,part_forced,Bool.or_true,Bool.or_false,add,scale,ih]
    exact combine h _ _

theorem centered_mean (p : unitInterval) (f : Fn n) :
    box_variance p f = mu p (fun x => f x ^ 2) - (mu p f)^2 := by
  have eq : box_variance p f = mu p (fun x => (f x ^ 2 - (2*mu p f)*f x) + (mu p f)^2) := by
    change mu p (fun x => (f x-mu p f)*(f x-mu p f)) = _
    congr 1; funext x; ring
  rw [eq,add,sub,scale,fixed]
  ring

theorem step_var (p : unitInterval) (f : Fn (n+1)) :
    box_variance p f =
      (p:ℝ)*box_variance p (part true f) + (1-p)*box_variance p (part false f) +
        (p:ℝ)*(1-p)*(mu p (part true f) - mu p (part false f))^2 := by
  simp only [centered_mean,sum_step (n:=n) p]
  unfold part;ring
end
end Density
#print axioms Density.total_mean
#print axioms Density.step_var

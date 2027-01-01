module
public import Overlay
@[expose] public section

open Finset Ordered PinnedSource BoxTransfer
open scoped Classical
namespace Density
noncomputable section
variable {d n r : ℕ} {p q u : unitInterval}


def spread (p q : unitInterval) (f : Fn n) := mu q (fun y => box_variance p (forced f y))
def delta (p : unitInterval) (f : Fn (n+1)) : Fn n :=
  fun y => mu p (forced (part true f) y) - mu p (forced (part false f) y)

theorem step_spread (h : mix p q u) (f : Fn (n+1)) :
    spread p q f = (u:ℝ)*spread p q (part true f) + (1-u)*spread p q (part false f) +
      (p:ℝ)*(1-u)*mu q (fun y => (delta p f y)^2) := by
  let a := spread p q (part true f)
  let b := spread p q (part false f)
  let c := mu q (fun y => (delta p f y)^2)
  have eq : spread p q f = (q:ℝ) * ((p:ℝ)*a+(1-p)*a) +
      (1-q)*((p:ℝ)*a+(1-p)*b + (p:ℝ)*(1-p)*c) := by
    unfold spread
    rw [split_step q]
    simp only [step_var (n:=n),part_forced,Bool.or_true,Bool.or_false,sub_self,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero,add,scale]
    rfl
  rw [eq]
  change _ = (u:ℝ)*a+(1-u)*b + (p:ℝ)*(1-u)*c
  rw [← combine h a b]
  unfold mix at h
  rw [h]
  ring

theorem spread_le (h : mix p q u) (f : Fn n) :
    (p:ℝ)*box_variance u f ≤ (u:ℝ)*spread p q f := by
  induction n with
  | zero =>
    simp only [spread,centered_mean,single,sub_self,mul_zero,le_refl]
  | succ n ih =>
    have h₁ := mul_le_mul_of_nonneg_left (ih (part true f)) u.2.1
    have h₂ := mul_le_mul_of_nonneg_left (ih (part false f)) (sub_nonneg.mpr u.2.2)
    have hx := jensen q (delta p f)
    have eq : mu q (delta p f) = mu u (part true f) - mu u (part false f) := by
      unfold delta
      rw [sub,total_mean h,total_mean h]
    rw [eq] at hx
    have h₃ := mul_le_mul_of_nonneg_left hx (show 0 ≤ (u:ℝ)*p*(1-u) from
      mul_nonneg (mul_nonneg u.2.1 p.2.1) (sub_nonneg.mpr u.2.2))
    rw [step_var,step_spread h]
    linarith only [h₁,h₂,h₃]
end
end Density
#print axioms Density.spread_le

module
public import DensityConclusion
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section

open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Seeds
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p u : unitInterval}
open Density

def dropAt (f : Fn n) (i : Fin n) : Fn n :=
  fun x => f (Function.update x i false) - f (Function.update x i true)

def total (p : unitInterval) (f : Fn n) := ∑ i, mu p (dropAt f i)

def poly : {k : ℕ} → Fn k → ℝ → ℝ
  | 0, f, _ => f (fun _ => false)
  | _k+1, f, a => a * poly (part true f) a + (1-a)*poly (part false f) a

theorem eval (p : unitInterval) (f : Fn n) : poly f p = mu p f := by
  induction n with
  | zero => rw [poly,single]
  | succ n ih => rw [poly,sum_step,ih,ih]

theorem head_drop (f : Fn (n+1)) (b : Bool) :
    part b (dropAt f 0) = fun x => part false f x - part true f x := by
  have front (a : Bool) (x : Bits n) : Function.update (prepend b x) 0 a = prepend a x := by
    funext i
    cases i using Fin.cases <;> simp [prepend]
  funext x
  simp only [part,dropAt,front]

theorem later_drop (f : Fn (n+1)) (b : Bool) (i : Fin n) :
    part b (dropAt f i.succ) = dropAt (part b f) i := by
  funext x
  simp only [part,dropAt,prepend,Fin.cons_update]

theorem total_step (p : unitInterval) (f : Fn (n+1)) :
    total p f = mu p (part false f) - mu p (part true f) +
      ((p:ℝ)*total p (part true f) + (1-p)*total p (part false f)) := by
  rw [total,Fin.sum_univ_succ]
  congr 1
  · rw [sum_step,head_drop,head_drop,sub]
    ring
  simp only [total,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [sum_step,later_drop,later_drop]

theorem russo (p : unitInterval) (f : Fn n) : HasDerivAt (poly f) (-total p f) (p:ℝ) := by
  induction n with
  | zero =>
    have ht : total p f = 0 := by simp [total]
    rw [ht,neg_zero]
    exact hasDerivAt_const (p:ℝ) _
  | succ n ih =>
    have h := ((hasDerivAt_id' (p:ℝ)).fun_mul (ih (part true f))).add
      (((hasDerivAt_id' (p:ℝ)).const_sub 1).fun_mul (ih (part false f)))
    rw [eval,eval] at h
    rw [total_step]
    convert h using 1
    · funext w; rw [poly];rfl
    ring

theorem small_total (hpu : (p:ℝ) < u) (f : Fn n) {b : ℝ}
    (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ b) :
    ∃ q : unitInterval, (p:ℝ) < q ∧ (q:ℝ) < u ∧ ((u:ℝ)-p)*total q f ≤ b := by
  let a (v : ℝ) : unitInterval := ⟨min 1 (max 0 v),by constructor <;> simp⟩
  have fix (v : ℝ) (hv : v ∈ Set.Icc (p:ℝ) (u:ℝ)) : (a v:ℝ) = v :=
    by simp only [a,max_eq_right (p.2.1.trans hv.1),min_eq_right (hv.2.trans u.2.2)]
  have h (v : ℝ) (hv : v ∈ Set.Icc (p:ℝ) (u:ℝ)) :
      HasDerivAt (poly f) (-total (a v) f) v := by
    have hx := russo (a v) f
    rwa [fix v hv] at hx
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope (poly f) (fun w => -total (a w) f) hpu
    (fun w hw => (h w hw).continuousAt.continuousWithinAt) (fun w hw => h w (Set.Ioo_subset_Icc_self hw))
  refine ⟨a v,by rw [fix v (Set.Ioo_subset_Icc_self hv)];exact hv.1,
    by rw [fix v (Set.Ioo_subset_Icc_self hv)]; exact hv.2,?_⟩
  rw [eval,eval,eq_div_iff (sub_ne_zero.mpr hpu.ne')] at he
  have hlo : 0 ≤ mu u f := (Density.fixed (n:=n) u 0).symm.le.trans (Density.monotone u (f:=fun _ => 0) (g:=f) hn)
  have hup : mu p f ≤ b := (Density.monotone p (f:=f) (g:=fun _ => b) hb).trans_eq (Density.fixed p b)
  linarith only [hlo,hup,he]

end
end Seeds
#print axioms Seeds.russo
#print axioms Seeds.small_total

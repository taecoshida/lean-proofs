module
public import LegalSite
@[expose] public section

open Finset Ordered PinnedSource BoxTransfer
open scoped Classical
namespace Density
noncomputable section
variable {d n r : ℕ} {p q u : unitInterval}

variable (e : Fin n ↪ Site d) (i : Fin n)

theorem site_energy (h : mix p q u) (f : Fn n) :
    mu q (fun y => mu p (action e i (forced f y))) ≤
      (1-(q:ℝ))*mu u (action e i f) := by
  let g : Fn n := fun y => mu p (forced (action e i f) y)
  have hg (y : Bits n) : g (Function.update y i false) = g y := by
    unfold g
    congr 1
    funext x
    simp only [forced,change_second,action_blind]
  rw [← total_mean h,← omit_one i q g hg]
  apply monotone
  intro y
  have hl := monotone p (fun x => action_le e i f x y)
  refine hl.trans_eq ?_
  cases hy : y i
  · rfl
  exact fixed _ _

theorem exact_energy (p : unitInterval) (f : Fn n) :
    box_energy p e f = (p:ℝ)*(1-p) * ∑ i, mu p (action e i f) := by
  rw [box_energy,Ordered.energy,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← scale]
  unfold mu
  congr 1
  funext x
  obtain ⟨x,⟨⟩⟩ := x
  simp only [Pi.mul_apply,bernoulli_variance,change,action]
  ring

theorem mean_sum (q : unitInterval) (f : Fin n → Fn n) :
    mu q (fun y => ∑ i, f i y) = ∑ i, mu q (f i) := by
  simp only [expand,mul_sum]
  rw [sum_comm]

theorem energy_lift (h : mix p q u) (f : Fn n) :
    (u:ℝ)*mu q (fun y => box_energy p e (forced f y)) ≤ (p:ℝ)*box_energy u e f := by
  have he := sum_le_sum (s:=univ) fun i _ => site_energy e i h f
  rw [← mul_sum] at he
  simp only [exact_energy,scale]
  rw [mean_sum q (fun i y => mu p (action e i (forced f y)))]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2))) u.2.1) ?_
  unfold mix at h
  rw [h]
  exact le_of_eq (by ring)

end
end Density
#print axioms Density.energy_lift

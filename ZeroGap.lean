module
public import Variational
@[expose] public section


/-! Vanishing of the infinite-volume variational gap at every density
where the ordinary percolation probability is zero. -/
open MeasureTheory Filter
namespace PinnedSource
noncomputable section
variable {d : ℕ}

theorem test_energy (S : Finset (Site d)) (p : unitInterval) (x : Site d) (hx : x ∉ S) :
    energy S p (test x) = (∫ η, permission S x η ∂law d p) * ((p:ℝ)*(1-p)) := by
  have hv (y : Site d) (h : y ≠ x) (η : Config d) : localVar S p (test x) y η = 0 := by
    simp [localVar,test,Function.update_of_ne h.symm]
  have h0 (η : Config d) : localVar S p (test x) x η = (p:ℝ)*(1-p) := by
    simp [localVar,test,readBit]
  unfold energy
  rw [tsum_eq_single x (fun y hy => by simp [term,hv y hy])]
  simp only [term,ite_eq_right hx,h0,integral_mul_const]

theorem trial (S : Finset (Site d)) (p : unitInterval) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (x : Site d) (hx : x ∉ S) :
    (∫ η, permission S x η ∂law d p) ∈ quotients S p := by
  have h : 0 < (p:ℝ)*(1-p) := mul_pos hp (sub_pos.mpr hp')
  refine ⟨test x,⟨{x},fun η ξ hh => congrArg readBit (hh x (by simp))⟩,?_,?_⟩
  · rwa [test_var S p x hx]
  rw [test_energy S p x hx,test_var S p x hx,mul_div_cancel_right₀ _ h.ne']

theorem zero_gap (hd : 1 ≤ d) (S : Finset (Site d)) (p : unitInterval)
    (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) (ht : theta d p = 0) : gap S p = 0 := by
  have : Infinite (Site d) := Infinite.of_injective (fun z : ℤ => fun _ : Fin d => z)
    (fun _ _ he => congrFun he ⟨0,hd⟩)
  have he := S.eventually_cofinite_notMem
  apply le_antisymm
  · apply ge_of_tendsto (mean_tends_zero S p ht)
    exact he.mono (fun x hx => csInf_le (quotients_bdd S p) (trial S p hp hp' x hx))
  · obtain ⟨x,hx⟩ := he.exists
    refine le_csInf ⟨_,trial S p hp hp' x hx⟩ ?_
    rintro _ ⟨f,_,hv,rfl⟩
    exact div_nonneg (energy_nonneg S p f) hv.le
end
end PinnedSource
#check PinnedSource.zero_gap
#print axioms PinnedSource.test_energy
#print axioms PinnedSource.trial
#print axioms PinnedSource.zero_gap

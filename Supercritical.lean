module
public import SiteCoupling
@[expose] public section

open Finset Ordered Unpin PinnedSource Links MeasureTheory BoxTransfer
open scoped Classical
namespace Renormalization
noncomputable section
variable {d t r j n : ℕ} {x y z : Site d} {η ξ : Config d}
open ProbabilityTheory Filter Topology


def occupied (d : ℕ) := {x : ℝ | ∃ q : unitInterval, x = (q:ℝ) ∧ 0 < theta d q}

theorem populated (hd : 2 ≤ d) : ∃ x ∈ occupied d, x < 1 := by
  let A := cost d * 3^d
  have ha : 0 < A := mul_pos (cost_pos _) (by positivity)
  have hv : 0 < 1 / (A+2) := by positivity
  have hv' : 1 / (A+2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let p : unitInterval := ⟨1 - 1 / (A+2),by constructor <;> linarith⟩
  have hp : 0 < (p:ℝ) := sub_pos.mpr hv'
  have hp' : (p:ℝ) < 1 := sub_lt_self 1 hv
  have he : dense d p := by
    change A * (1 - (1 - 1 / (A+2))) ≤ 1
    rw [sub_sub_cancel,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨p,⟨p,rfl,?_⟩,hp'⟩
  exact percolates p _ hd (by decide : 1 ≤ 1) hp hp' (dense_trigger p he)

theorem crit_bounds (hd : 2 ≤ d) : 0 ≤ critical d ∧ critical d < 1 := by
  obtain ⟨x,hx,h⟩ := populated hd
  have hm : ∀ a ∈ occupied d, 0 ≤ a := by rintro a ⟨q,rfl,_⟩;exact q.2.1
  exact ⟨le_csInf (show (occupied d).Nonempty from ⟨x,hx⟩) hm,
    (csInf_le ⟨0,hm⟩ hx).trans_lt h⟩

variable (p : unitInterval)
theorem supercritical (hd : 2 ≤ d) (hc : critical d < (p:ℝ)) : 0 < theta d p := by
  obtain ⟨x,hx,_⟩ := populated hd
  obtain ⟨_,⟨q,rfl,ht⟩,h⟩ := exists_lt_of_csInf_lt (show (occupied d).Nonempty from ⟨x,hx⟩) hc
  exact ht.trans_le (theta_mono q p d h.le)

theorem abundance (h : 0 < theta d p) :
    Tendsto (fun r => miss p (0 : Site d) r) atTop (𝓝 0) := by
  let A := fun r : ℕ => {η : Config d | ∀ x, inside x 0 r → ¬(cluster η x).Infinite}
  have hm : ∀ r, MeasurableSet (A r) := fun r => measurableSet_setOfPred.mpr
    (Measurable.forall fun x => Measurable.forall fun _ => (measurable_inf x).not)
  have ha : Antitone A :=
    fun _ _ h _ hη x hx => hη x fun i => (hx i).trans h
  have hz : (law d p).real (⋂ r, A r) = 0 := by
    refine measureReal_mono_null ?_ (extinction_zero p h)
    intro η hη x
    exact not_not.mp (Set.mem_iInter.mp hη (dist1 (x-0)) x (one_norm x 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (falling p A hm ha hz) (fun _ => measureReal_nonneg) ?_
  exact fun r => measureReal_mono fun η hη x hx hi => hη ⟨x,hx,infinite_large.mp hi r⟩

end
end Renormalization
#print axioms Renormalization.crit_bounds
#print axioms Renormalization.supercritical
#print axioms Renormalization.abundance

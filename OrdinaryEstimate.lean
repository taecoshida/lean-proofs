module
public import IntervalEstimate
@[expose] public section

/-! Bernoulli site percolation. Match the *second* bound in (1.7)
of Drewitz, Ráth and Sapozhnikov, arXiv:1212.2885, at the origin.
This file proves the implication from that bound. -/
open Finset Ordered PinnedSource BoxTransfer
open scoped Classical
namespace Density
noncomputable section
variable {d n r : ℕ} {p q u : unitInterval}
open Renormalization Links MeasureTheory Filter Topology


def substantial (η : Config d) (y : Site d) (R : ℕ) : Prop :=
  ∃ v ∈ cluster η y, ∃ w ∈ cluster η y, (R:ℝ) / 10 ≤ dist1 (v-w)

def connectedAt (d R : ℕ) := {η : Config d |
  ∀ y, inside y 0 R → substantial η y R →
    ∀ z, inside z 0 R → substantial η z R → z ∈ cluster (clip η 0 (2*R)) y}

/-- Only the second part of (1.7) for a single parameter, with (1.6). -/
def estimate (d : ℕ) (p : unitInterval) : Prop :=
  ∃ (f : ℕ → ℝ) (δ : ℝ), 0 < δ ∧
    (∀ᶠ R : ℕ in atTop, (Real.log (R:ℝ))^(1+δ) ≤ f R) ∧
    ∀ R : ℕ, 1 ≤ R → 1 - Real.exp (-(f R)) ≤ (law d p).real (connectedAt d R)

theorem cutoff_iff (R a : ℕ) : (R:ℝ)/10 ≤ a ↔ (R+9)/10 ≤ a := by
  rw [div_le_iff₀ (by norm_num)]
  have he : (R:ℝ) ≤ (a:ℝ)*10 ↔ R ≤ a*10 := by norm_cast
  rw [he]; omega

theorem connection_event (d R : ℕ) :
    connectedAt d R = {η | separated (0 : Site d) R η}ᶜ := by
  ext η
  simp only [connectedAt,Set.mem_ofPred_eq,Set.mem_compl_iff,separated,large,
    substantial,cutoff_iff]
  push Not
  rfl

theorem estimate_merges (h : estimate d p) : merges d p := by
  obtain ⟨f,δ,hδ,hf,he⟩ := h
  have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (max 1 (Real.log (2*toll d))))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.and hf)
  intro n
  let r := n+N+1
  let R := 4*r
  refine ⟨r,by unfold r;omega,?_⟩
  obtain ⟨ht',hb⟩ := hN R (by unfold R r; omega)
  change max 1 (Real.log (2*toll d)) ≤ Real.log (R:ℝ) at ht'
  have hT : 0 < 2*toll d := by have := toll_pos d; positivity
  have hle : 2*toll d ≤ Real.exp (f R) := by
    rw [← Real.log_le_iff_le_exp hT]
    calc
      _ ≤ Real.log R := (max_le_iff.mp ht').2
      _ = (Real.log R)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le (max_le_iff.mp ht').1
        (show (1:ℝ) ≤ 1+δ by linarith)).trans hb
  have hm := he R (by unfold R r; omega)
  rw [connection_event,measureReal_compl (measurableSet_setOfPred.mpr
    (measurable_separated 0 R)),probReal_univ,Real.exp_neg,sub_le_sub_iff_left] at hm
  exact (mul_le_mul_of_nonneg_left hm hT.le).trans
    (mul_inv_le_one_of_le₀ hle (Real.exp_pos _).le)

end
end Density
#print axioms Density.estimate_merges

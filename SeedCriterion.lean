module
public import SeedMesh
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Seeds
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p u : unitInterval}

theorem mesh_mass (p : unitInterval) (hd : 2 ≤ d) (hr : 1 ≤ r) (hs : s ≤ r) :
    massLE p (mesh hd hr hs) ((7:ℝ)^d * (missing d p s r + risk d p s r)) := by
  intro x
  have h (y : Site d) :
      (law d p).real {η | ¬healthy y s r η} ≤ missing d p s r + risk d p s r := by
    rw [← missing_eq p y,← risk_eq p y]
    have he : {η | ¬healthy y s r η} ⊆ {η | ¬spanAt y s r η} ∪ {η | fork y s r η} := by
      intro η hη
      change ¬spanAt y s r η ∨ fork y s r η
      change ¬(spanAt y s r η ∧ ¬fork y s r η) at hη
      tauto
    exact (measureReal_mono he).trans (measureReal_union_le _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show (#(grid x 3 (8*r)):ℝ) ≤ 7^d by exact_mod_cast grid_size x 3 (8*r))
    (show 0 ≤ missing d p s r + risk d p s r from add_nonneg measureReal_nonneg measureReal_nonneg))
  apply failure_union p _ (fun y => {η | ¬healthy y s r η}) _ _ (fun y _ => h y)
  intro η he
  change ¬∀ z, inside z x (24*r) → healthy (snap (8*r) z) s r η at he
  push Not at he
  obtain ⟨z,hz,hg⟩ := he
  exact ⟨_,on_grid (by omega) (show inside z x (3*(8*r)) by rw [show 3*(8*r)=24*r by omega];exact hz),hg⟩

def penalty (d : ℕ) := 2*cut d*7^d

theorem penalty_pos (d : ℕ) : 0 < penalty d := by unfold penalty cut Renormalization.factor; positivity

theorem mesh_gap (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (hr : 1 ≤ r) (hs : s ≤ r)
    (hl : penalty d * missing d p s r ≤ 1) (hf : penalty d * risk d p s r ≤ 1) :
    positiveGap d p := by
  let v := (7:ℝ)^d * (missing d p s r + risk d p s r)
  have hv : cut d * v ≤ 1 := by unfold penalty at hl hf;unfold v;linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (fee d (24*r) * v)
  obtain ⟨t,ht,B,hB⟩ := contract p hd (m:=m) _ (by omega) (mesh_mass p hd hr hs)
    hv (show fee d (24*r) * v ≤ (m:ℝ)+1 by linarith)
  exact finite_scale_gap p B hd ht hp hp' hB

/-- At the lower density only an increasing connection event is required.
The two clusters need not be unique there. -/
theorem finite_span (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hpu : (p:ℝ) < u) (hu : (u:ℝ) < 1)
    (hr : 1 ≤ r) (hs : s ≤ r)
    (hsize : penalty d * ((3:ℝ)^d * loadSize d s) ≤ (r:ℝ)*((u:ℝ)-p)*(p:ℝ)^loadSize d s)
    (hl : penalty d * missing d p s r ≤ 1) : positiveGap d u := by
  obtain ⟨q,hq,hq',he⟩ := two_arms d hpu hr hs
  apply Density.positive_lift (by omega) (hp.trans hq) hq'.le hu
  apply mesh_gap hd (hp.trans hq) (hq'.trans hu) hr hs
  · exact (mul_le_mul_of_nonneg_left (missing_le d s r hq.le) (penalty_pos d).le).trans hl
  have hv : 0 < (r:ℝ)*((u:ℝ)-p)*(p:ℝ)^loadSize d s :=
    mul_pos (mul_pos (by exact_mod_cast (show 0 < r by omega)) (sub_pos.mpr hpu)) (pow_pos hp _)
  apply le_of_mul_le_mul_left _ hv
  rw [mul_one,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left he (penalty_pos d).le).trans hsize

def corridors (d : ℕ) (p : unitInterval) :=
  ∃ s, ∀ R : ℕ, ∃ r ≥ R, penalty d * missing d p s r ≤ 1

theorem gap_of_corridors (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hpu : (p:ℝ) < u) (hu : (u:ℝ) < 1)
    (h : corridors d p) : positiveGap d u := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨R,hR⟩ := small_fork d s hp hpu _ (penalty_pos d)
  obtain ⟨r,hr,hl⟩ := hs (R+s+1)
  obtain ⟨q,hq,hq',hf⟩ := hR r (by omega)
  apply Density.positive_lift (by omega) (hp.trans hq) hq'.le hu
  exact mesh_gap hd (hp.trans hq) (hq'.trans hu) (by omega) (by omega)
    ((mul_le_mul_of_nonneg_left (missing_le d s r hq.le) (penalty_pos d).le).trans hl) hf

end
end Seeds
#print axioms Seeds.mesh_mass
#print axioms Seeds.finite_span
#print axioms Seeds.gap_of_corridors

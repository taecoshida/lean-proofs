module
public import BlockDecay
@[expose] public section

open Finset Ordered Unpin PinnedSource Links MeasureTheory BoxTransfer
open scoped Classical
namespace Renormalization
noncomputable section
variable {d t r j n : ℕ} {x y z : Site d} {η ξ : Config d}

variable (p : unitInterval) (B : Block d t) (hd : 2 ≤ d) (ht : 1 ≤ t)

theorem local_error (ht : 1 ≤ t) (h : trigger p B) (hj : 64 ≤ j) (hs : j ≤ 64*(4*t))
    (x : Site d) (E : Set (Config d))
    (cover : ∀ η ∈ E, ∃ z, inside z x (3*t) ∧ ¬B.good z η) :
    (law d p).real E ≤ budget d j / 6 := by
  refine fit hj hs measureReal_nonneg ?_
  have H := failure_union p (box x (3*t)) (fail B) E (fun η hη => by
    obtain ⟨z,hz,he⟩ := cover η hη
    exact ⟨z,box_mem.mpr hz,he⟩) (fun i _ => chance p B ht h i)
  refine (mul_le_mul_of_nonneg_left H (by unfold multiplier; positivity)).trans ?_
  have hf := fee_pos d ht
  rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_iff₀ hf,one_mul]
  exact (mul_le_mul_of_nonneg_left (count_le x ht (by omega))
    (by unfold multiplier; positivity)).trans (link_cost d t)

include hd ht in
theorem ordinary_trigger (h : trigger p B) :
    ordinary (selector hd ht B) (64+4*t) p := by
  intro j hj x y hy a b ha ha' hb hb'
  let s := selector hd ht B
  have hm : Measurable (fun η => ¬joint s x y a b j η) :=
    observable (x:=x) (t:=j/2) _ fun _ _ e => not_congr
      (joint_local s (by omega) ha' hb' hy e)
  rw [(prob_mark p hm).2]
  have hs := (brackets ht (show 4*t ≤ j by omega)).2
  rw [extent] at hs
  have ht' := extent_gt ht (level ht j)
  have H := tower_trigger p B hd ht h (level ht j)
  refine (local_error p _ (by omega) H (by omega : 64 ≤ j) (by omega) x _ ?_).trans
    (by have := budget_pos d j; linarith)
  intro η he
  by_contra! hf
  exact he (joint_tower hd ht B (by omega) hy ha ha' hb hb' hf)

/-- A single uniform local test suffices for both conclusions, independently
of any asymptotic local uniqueness estimate. -/
theorem finite_scale_gap (hd : 2 ≤ d) (ht : 1 ≤ t) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) (h : trigger p B) :
    ∃ a : ℝ, 0 < a ∧ (∀ r, 1 ≤ r → onBox d r p a) ∧
      ∀ S : Finset (Site d), S.Nonempty → a ≤ gap S p :=
  gap_from_links p _ (by omega) hp hp' (by omega : 8 ≤ 64+4*t)
    (ordinary_trigger p B hd ht h)

def dense (d : ℕ) (p : unitInterval) : Prop :=
  cost d * 3^d * (1-(p:ℝ)) ≤ 1

theorem dense_trigger (h : dense d p) : trigger p (initial d) := by
  intro x
  refine (mul_le_mul_of_nonneg_left (initial_failure p x) (fee_pos d (by decide : 1 ≤ 1)).le).trans ?_
  simpa [fee,← mul_assoc,dense] using h

/-- Explicit high-density regime. No percolation estimate is an input. -/
theorem dense_gap (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) (h : dense d p) :
    ∃ a : ℝ, 0 < a ∧ (∀ r, 1 ≤ r → onBox d r p a) ∧
      ∀ S : Finset (Site d), S.Nonempty → a ≤ gap S p :=
  finite_scale_gap p _ hd (by decide : 1 ≤ 1) hp hp' (dense_trigger p h)

theorem percolates (hd : 2 ≤ d) (ht : 1 ≤ t) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) (h : trigger p B) :
    0 < theta d p := by
  obtain ⟨a,ha,_,hgap⟩ := finite_scale_gap p B hd ht hp hp' h
  refine lt_of_le_of_ne (show 0 ≤ theta d p from measureReal_nonneg) fun e => ?_
  have hz := hgap {0} (singleton_nonempty _)
  rw [zero_gap (by omega) _ _ hp hp' e.symm] at hz
  exact ha.not_ge hz

#print axioms finite_scale_gap
#print axioms dense_gap
#print axioms percolates
end
end Renormalization

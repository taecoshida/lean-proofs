module
public import Selection
@[expose] public section

open Finset Ordered Unpin PinnedSource
open scoped Classical
namespace Links
noncomputable section
variable {n k d r t V : ℕ} {x y z : Site d} {e : Fin n ↪ Site d} (p : unitInterval)


open MeasureTheory

theorem measurable_path (x y : Site d) : Measurable (fun η => y ∈ cluster η x) :=
  Measurable.exists (fun m => measurable_walk x y m)

theorem measurable_large (x : Site d) (r : ℕ) : Measurable (fun η => large η x r) :=
  Measurable.exists (fun y => (measurable_path x y).and
    (Measurable.exists fun z => (measurable_path x z).and measurable_const))

theorem measurable_absent (x : Site d) (r : ℕ) : Measurable (absent x r) :=
  (Measurable.exists (fun y => measurable_const.and (measurable_large y r))).not

theorem measurable_clip (x : Site d) (r : ℕ) : Measurable (fun η => clip η x r) := by
  apply Measurable.of_eval
  intro y
  by_cases h : inside y x r
  · simp only [clip,ite_eq_left h]; exact measurable_pi_apply _
  simp only [clip,ite_eq_right h]; exact measurable_const

theorem measurable_separated (x : Site d) (r : ℕ) : Measurable (separated x r) := by
  unfold separated
  refine Measurable.exists fun y => measurable_const.and ((measurable_large y _).and ?_)
  refine Measurable.exists fun z => measurable_const.and ((measurable_large z _).and ?_)
  exact ((measurable_path y z).comp (measurable_clip x _)).not

theorem prob_mark {P : Config d → Prop} (h : Measurable P) :
    Integrable (fun η => mark (P η)) (law d p) ∧
    (∫ η, mark (P η) ∂law d p) = (law d p).real {η | P η} := by
  have hs := measurableSet_setOfPred.mpr h
  have he : (fun η => mark (P η)) = Set.indicator {η | P η} (fun _ => (1:ℝ)) := by
    funext η
    by_cases hh : P η <;> simp [mark,hh]
  rw [he]
  exact ⟨(integrable_const _).indicator hs, integral_indicator_one hs⟩

def miss (p : unitInterval) (x : Site d) (r : ℕ) := (law d p).real {η | absent x r η}
def apart (p : unitInterval) (x : Site d) (r : ℕ) := (law d p).real {η | separated x r η}

theorem union_bound {a b j : ℕ} (hj : 64 ≤ j) (hy : inside y x 1)
    (ha : j ≤ a) (ha' : a ≤ j+1) (hb : j ≤ b) (hb' : b ≤ j+1) :
    (∫ η, mark (¬joint (scheme d) x y a b j η) ∂law d p) ≤
      miss p x (a/32) + miss p y (b/32) + apart p x (wide a b) := by
  obtain ⟨ha₁,he₁⟩ := prob_mark p (measurable_absent x (a/32))
  obtain ⟨ha₂,he₂⟩ := prob_mark p (measurable_absent y (b/32))
  obtain ⟨ha₃,he₃⟩ := prob_mark p (measurable_separated x (wide a b))
  rw [miss,miss,apart,← he₁,← he₂,← he₃,← integral_add' ha₁ ha₂,← integral_add' (ha₁.add ha₂) ha₃]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => mark_pos _) ((ha₁.add ha₂).add ha₃)
  refine ae_of_all _ fun η => ?_
  simp only [Pi.add_apply]
  have h₁ := mark_pos (absent x (a/32) η)
  have h₂ := mark_pos (absent y (b/32) η)
  have h₃ := mark_pos (separated x (wide a b) η)
  rcases mark_bit (¬ joint (scheme d) x y a b j η) with hh|hh
  · rw [hh]; exact add_nonneg (add_nonneg h₁ h₂) h₃
  rw [hh]
  by_cases h : absent x (a/32) η
  · rw [show mark (absent x (a/32) η) = 1 from ite_eq_left h]; linarith
  by_cases h' : absent y (b/32) η
  · rw [show mark (absent y (b/32) η) = 1 from ite_eq_left h']; linarith
  by_cases h'' : separated x (wide a b) η
  · rw [show mark (separated x (wide a b) η) = 1 from ite_eq_left h'']; linarith
  simp [mark,combine hj hy ha ha' hb hb' h h' h''] at hh

#print axioms prob_mark
#print axioms union_bound
end
end Links

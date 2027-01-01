module
public import IntervalArms
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Seeds
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p u : unitInterval}

def spanAt (x : Site d) (s r : ℕ) (η : Config d) :=
  ∀ e : Site d, inside e 0 1 → e ≠ 0 →
    ∃ a, inside a x s ∧ ∃ b, inside b (x + embed (8*r) e) s ∧
        b ∈ cluster (clip η x (16*r)) a

theorem span_local (h : ∀ z, inside z x (16*r) → η z = ξ z) :
    spanAt x s r η ↔ spanAt x s r ξ := by
  have he : clip η x (16*r) = clip ξ x (16*r) := by
    funext z
    unfold clip
    split
    next hi => exact h _ hi
    rfl
  unfold spanAt
  rw [he]

theorem span_increases (h : ∀ z, η z = true → ξ z = true)
    (hs : spanAt x s r η) : spanAt x s r ξ := by
  intro e he hn
  obtain ⟨a,ha,b,hb,hc⟩ := hs e he hn
  refine ⟨a,ha,b,hb,enlarge ?_ a hc⟩
  intro z hz
  obtain ⟨hi,ho⟩ := clip_inside hz
  simp [clip,hi,h z ho]

theorem span_moves (a : Site d) (h : ∀ v, ξ (v+a) = η v)
    (hs : spanAt x s r η) : spanAt (x+a) s r ξ := by
  intro e he hn
  obtain ⟨b,hb,c,hc,hbc⟩ := hs e he hn
  refine ⟨_,move_in a hb,_,?_,(translated a h).mp hbc⟩
  rw [add_right_comm x]
  exact move_in a hc

def missing (d : ℕ) (p : unitInterval) (s r : ℕ) :=
  (law d p).real {η | ¬spanAt 0 s r η}

theorem missing_eq (p : unitInterval) (x : Site d) (s r : ℕ) :
    (law d p).real {η | ¬spanAt x s r η} = missing d p s r := by
  apply same p (fun x η => ¬spanAt x s r η) _ x
  intro z η ξ a h hf he
  have hh (v : Site d) : η (v + -a) = ξ v := by simpa using (h (v + -a)).symm
  exact hf (by simpa using span_moves (-a) hh he)

theorem missing_le (d s r : ℕ) (h : (p:ℝ) ≤ u) : missing d u s r ≤ missing d p s r := by
  have hl := projectLaw (d:=d) p u h p low (lower_law p u h)
  have hh := projectLaw (d:=d) p u h u high (upper_law p u h)
  have hm : Measurable (spanAt (0 : Site d) s r) := observable _ fun _ _ h => span_local h
  have ha := measurableSet_setOfPred.mpr hm.not
  unfold missing
  rw [← hl.measureReal_preimage ha.nullMeasurableSet,← hh.measureReal_preimage ha.nullMeasurableSet]
  have hle : ∀ i, low i = true → high i = true := by decide
  exact measureReal_mono (fun ω hω he => hω (span_increases
    (η:=projectBits low ω) (ξ:=projectBits high ω) (fun i => hle (ω i)) he))

theorem remote (hr : 1 ≤ r) (hs : s ≤ r) {e : Site d}
    (he : inside e 0 1) (hn : e ≠ 0) (hy : inside y (x + embed (8*r) e) s) :
    ¬inside y x (4*r) := by
  intro h
  apply hn
  funext i
  have hi : inside (x + embed (8*r) e) x (s+4*r) := concat (Links.flip hy) h le_rfl
  have hl := hi i
  have he' := he i
  simp [embed] at hl he' ⊢
  rcases show e i = -1 ∨ e i = 0 ∨ e i = 1 by omega with hm|hm|hm
  · rw [hm] at hl; simp at hl; omega
  · exact hm
  rw [hm] at hl; simp at hl; omega

theorem route_through (hr : 1 ≤ r) (hs : s ≤ r) (ha : inside y x s)
    (hb : ¬inside z x (4*r)) (hc : z ∈ cluster η y) : through η x r y := by
  obtain ⟨v,_,hv,hg⟩ := exit_at (show inside y x (4*r) from fun i => (ha i).trans (by omega)) hc hb
  exact ⟨v,hg,hv⟩

def chosen (x : Site d) (s r : ℕ) (η : Config d) : Site d :=
  if h : ∃ a, inside a x s ∧ through η x r a then h.choose else x

theorem chosen_near (x : Site d) (s r : ℕ) (η : Config d) : inside (chosen x s r η) x s := by
  unfold chosen
  split
  next h => exact h.choose_spec.1
  exact selfIn _ _

theorem chosen_long (hd : 2 ≤ d) (hr : 1 ≤ r) (hs : s ≤ r) (h : spanAt x s r η) :
    through η x r (chosen x s r η) := by
  let e : Site d := fun _ => 1
  have he : inside e 0 1 := by intro i; simp [e]
  have hn : e ≠ 0 := fun h' => by simpa [e] using congrFun h' ⟨0,by omega⟩
  obtain ⟨a,ha,b,hb,hc⟩ := h e he hn
  have hv : ∃ a, inside a x s ∧ through η x r a :=
    ⟨_,ha,route_through hr hs ha (remote hr hs he hn hb)
      (enlarge (fun _ hh => (clip_inside hh).2) _ hc)⟩
  rw [chosen,dite_eq_left hv]
  exact hv.choose_spec.2

end
end Seeds
#print axioms Seeds.missing_le
#print axioms Seeds.chosen_long

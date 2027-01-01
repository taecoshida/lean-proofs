module
public import BlockStep
@[expose] public section

open Finset Ordered Unpin PinnedSource Links MeasureTheory
open scoped Classical
namespace Renormalization
noncomputable section
variable {d t r j n : ℕ} {x y z : Site d} {η ξ : Config d}

theorem bothWays (P : Site d → Prop) (R : Site d → Site d → Prop)
    (trans : ∀ u v w, R u v → R v w → R u w)
    (step : ∀ u v, inside v u 1 → P u → P v → R u v)
    {u v : Site d} (hu : inside u x r) (hv : inside v x r)
    (ok : ∀ w, inside w x r → (∀ i, u i = v i → w i = u i) → P w) :
    R u v ∧ R v u :=
  interpolate P (fun a b => R a b ∧ R b a)
    (fun a b c f g => ⟨trans a b c f.1 g.1,trans c b a g.2 f.2⟩)
    (fun a b h ha hb => ⟨step a b h ha hb,step b a (Links.flip h) hb ha⟩) hu hv ok

/-- A box containing one island of bad centers. A second coordinate is
needed to skirt the island while leaving one safe coordinate unchanged. -/
theorem bypass (hd : 2 ≤ d) (ht : 1 ≤ t) (P : Site d → Prop)
    (R : Site d → Site d → Prop) (trans : ∀ u v w, R u v → R v w → R u w)
    (step : ∀ u v, inside v u 1 → P u → P v → R u v)
    (b : Site d) (safe : ∀ z, inside z x (16*t) → ¬inside z b (2*t) → P z)
    {u v : Site d} (hu : inside u x (16*t)) (hv : inside v x (16*t))
    (su : ¬inside u b (2*t)) (sv : ¬inside v b (2*t)) : R u v := by
  let c : Site d := fun i => if b i ≤ x i then x i + 12*t else x i - 12*t
  have hc : inside c x (16*t) := by intro i; unfold c; split <;> omega
  have far (i : Fin d) : 2*t < (c i - b i).natAbs := by unfold c; split <;> omega
  have reach (a : Site d) (ha : inside a x (16*t)) (sa : ¬inside a b (2*t)) :
      R a c ∧ R c a := by
    obtain ⟨i,hi⟩ := not_forall.mp sa
    have : ∃ k : Fin d, k ≠ i := by
      by_cases e : i.val = 0
      · exact ⟨⟨1,by omega⟩,fun h => by have := congrArg Fin.val h; simp [e] at this⟩
      exact ⟨⟨0,by omega⟩,fun h => e (congrArg Fin.val h.symm)⟩
    obtain ⟨k,hk⟩ := this
    let a' : Site d := fun j => if j = k then c j else a j
    have h' : inside a' x (16*t) := by
      intro j
      unfold a'
      split
      · exact hc j
      exact ha j
    have h₁ : R a a' ∧ R a' a := by
      apply bothWays P R trans step ha h'
      intro w hw he
      refine safe _ hw fun hh => hi ?_
      rw [← he i (by simp [a',Ne.symm hk])]
      exact hh i
    have h₂ : R a' c ∧ R c a' := by
      apply bothWays P R trans step h' hc
      intro w hw he
      refine safe _ hw fun hh => (far k).not_ge ?_
      have eq : a' k = c k := ite_eq_left rfl
      simpa only [he k eq,eq] using hh k
    exact ⟨trans _ _ _ h₁.1 h₂.1,trans _ _ _ h₂.2 h₁.2⟩
  exact trans _ _ _ (reach _ hu su).1 (reach _ hv sv).2

variable (B : Block d t)

def clean (x : Site d) (η : Config d) := ∀ z, inside z x (2*t) → B.good z η

def sparse (x : Site d) (η : Config d) :=
  ∀ u v, inside u x (32*t) → inside v x (32*t) →
    ¬B.good u η → ¬B.good v η → inside u v (2*t)

def focus (x : Site d) (η : Config d) : Site d :=
  if clean B x η then x else fun i => x i + 8*t

theorem offset (x : Site d) (η : Config d) : inside (focus B x η) x (8*t) := by
  unfold focus
  split
  · exact selfIn _ _
  intro i
  dsimp; omega

theorem sanctuary (hd : 2 ≤ d) (ht : 1 ≤ t) (h : sparse B x η) :
    clean B (focus B x η) η := by
  unfold focus
  split
  next hc => exact hc
  next hc =>
    unfold clean at hc ⊢
    push Not at hc
    obtain ⟨u,hu,hgu⟩ := hc
    intro v hv
    by_contra hgv
    have off : inside (fun i => x i + 8*t) x (8*t) := by intro i; dsimp; omega
    have hh := h u v (fun i => (hu i).trans (by omega)) (concat hv off (by omega)) hgu hgv
    let i : Fin d := ⟨0,by omega⟩
    have := hu i
    have ht1 := hv i; dsimp at ht1
    have := hh i
    omega

theorem connect (hd : 2 ≤ d) (ht : 1 ≤ t) (h : sparse B x η)
    {u v : Site d} (hu : inside u x (16*t)) (hv : inside v x (16*t))
    (su : clean B u η) (sv : clean B v η) :
    B.pick v η ∈ cluster (clip η x (64*t)) (B.pick u η) := by
  let P (z : Site d) := inside z x (16*t) ∧ B.good z η
  let R (a b : Site d) := B.pick b η ∈ cluster (clip η x (64*t)) (B.pick a η)
  have trans : ∀ a b c, R a b → R b c → R a c := fun _ _ _ => splice
  have step : ∀ a b, inside b a 1 → P a → P b → R a b := by
    intro a b hab ha hb
    refine enlarge ?_ _ (B.join a b η hab ha.2 hb.2)
    intro z hz
    obtain ⟨hz',he⟩ := clip_inside hz
    simp only [clip,ite_eq_left (concat hz' ha.1 (show t+16*t ≤ 64*t by omega)),he]
  by_cases all : ∀ z, inside z x (16*t) → B.good z η
  · exact interpolate P R trans step hu hv fun z hz _ => ⟨hz,all z hz⟩
  push Not at all
  obtain ⟨b,hb,hg⟩ := all
  refine bypass hd ht P R trans step b ?_ hu hv (fun e => hg (su b (Links.flip e)))
    (fun e => hg (sv b (Links.flip e)))
  intro z hz he
  exact ⟨hz,Classical.byContradiction fun he' => he (h z b (fun i => (hz i).trans (by omega))
    (fun i => (hb i).trans (by omega)) he' hg)⟩

#print axioms connect
end
end Renormalization

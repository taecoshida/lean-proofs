module
public import LocalUniqueness
@[expose] public section

open Finset Ordered Unpin PinnedSource Links MeasureTheory
open scoped Classical
namespace Renormalization
noncomputable section
variable {d t r j n : ℕ} {x y z : Site d} {η ξ : Config d}

structure Block (d t : ℕ) where
  pick : Site d → Config d → Site d
  good : Site d → Config d → Prop
  near : ∀ u ω, inside (pick u ω) u t
  read : ∀ u ω ν, (∀ v, inside v u t → ω v = ν v) → pick u ω = pick u ν
  localGood : ∀ u ω ν, (∀ v, inside v u t → ω v = ν v) → (good u ω ↔ good u ν)
  join : ∀ u v ω, inside v u 1 → good u ω → good v ω →
    pick v ω ∈ cluster (clip ω u t) (pick u ω)

theorem selfIn (x : Site d) (r : ℕ) : inside x x r := fun i => by simp

theorem splice (h : y ∈ cluster η x) (h' : z ∈ cluster η y) : z ∈ cluster η x := by
  obtain ⟨k,hk⟩ := h'
  induction k generalizing z with
  | zero => exact hk.1 ▸ h
  | succ k ih =>
    obtain ⟨⟨v,hv,hn⟩,hz⟩ := hk
    obtain ⟨l,hl⟩ := ih hv
    exact ⟨l+1,⟨v,hl,hn⟩,hz⟩

theorem unitWalk (ha : inside y x 1) (ho : ∀ z, inside z x 1 → η z = true) :
    y ∈ cluster η x := by
  let f (S : Finset (Fin d)) : Site d := fun i => if i ∈ S then y i else x i
  have hf (S : Finset (Fin d)) : f S ∈ cluster η x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,by funext i; simp [f],ho _ (by simp [f,selfIn])⟩
    | @insert i S hi ih =>
      by_cases he : y i = x i
      · have : f (insert i S) = f S := by
          funext k
          by_cases hk : k = i
          · subst k; simp [f,he]
          simp [f,hk]
        exact this.symm ▸ ih
      obtain ⟨l,hl⟩ := ih
      refine ⟨l+1,⟨_,hl,⟨(i,decide (y i > x i)),?_⟩⟩,ho _ ?_⟩
      · funext k
        by_cases hk : k = i
        · subst k
          have := ha i
          simp [f,hi]
          split <;> omega
        simp [f,hk]
      intro k
      simp only [f]
      split
      · exact ha k
      simp
  simpa [f] using hf univ

def initial (d : ℕ) : Block d 1 where
  pick u _ := u
  good u ω := ∀ v, inside v u 1 → ω v = true
  near u _ := selfIn u 1
  read _ _ _ _ := rfl
  localGood _ _ _ h := ⟨fun g v hv => (h v hv).symm.trans (g v hv),
    fun g v hv => (h v hv).trans (g v hv)⟩
  join _ _ _ h g _ := unitWalk h fun v hv => by simp [clip,hv,g v hv]

/-- Move simultaneously along all coordinates, clamping at the target. -/
def along (u v : Site d) (k : ℕ) : Site d :=
  fun i => min (u i + k) (max (u i - k) (v i))

theorem interpolate (P : Site d → Prop) (R : Site d → Site d → Prop)
    (trans : ∀ u v w, R u v → R v w → R u w)
    (step : ∀ u v, inside v u 1 → P u → P v → R u v)
    {u v : Site d} (hu : inside u x r) (hv : inside v x r)
    (ok : ∀ w, inside w x r → (∀ i, u i = v i → w i = u i) → P w) : R u v := by
  have good (k : ℕ) : P (along u v k) := by
    apply ok
    · intro i
      have := hu i
      have := hv i
      unfold along
      omega
    intro i h
    unfold along
    omega
  have start : along u v 0 = u := by funext i; unfold along; omega
  have last : along u v (2*r) = v := by
    funext i
    have := hu i
    have := hv i
    unfold along
    omega
  have trail (k : ℕ) : R u (along u v k) := by
    induction k with
    | zero => exact step _ _ (by rw [start]; exact selfIn _ _) (start ▸ good 0) (good 0)
    | succ k ih =>
      refine trans _ _ _ ih (step _ _ ?_ (good k) (good _))
      intro i
      unfold along
      omega
  exact last ▸ trail (2*r)

#print axioms initial
#print axioms interpolate
end
end Renormalization

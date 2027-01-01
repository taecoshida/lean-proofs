module
public import LargeComponent
@[expose] public section

open Finset Ordered Unpin PinnedSource
open scoped Classical
namespace Links
noncomputable section
variable {n k d r t V : ℕ} {x y z : Site d} {e : Fin n ↪ Site d} (p : unitInterval)


def absent (x : Site d) (r : ℕ) (η : Config d) := ¬∃ y, inside y x r ∧ large η y r

def separated (x : Site d) (r : ℕ) (η : Config d) :=
  ∃ y, inside y x r ∧ large η y ((r+9)/10) ∧
    ∃ z, inside z x r ∧ large η z ((r+9)/10) ∧ z ∉ cluster (clip η x (2*r)) y

def pick (x : Site d) (r : ℕ) (ξ : Config d) : Site d :=
  if h : ∃ y, inside y x r ∧ large ξ y r then h.choose else x

theorem pick_near (x : Site d) (r : ℕ) (ξ : Config d) : inside (pick x r ξ) x r := by
  unfold pick
  split
  next h => exact h.choose_spec.1
  simp [inside]

theorem picked {η : Config d} (h : ¬absent x r η) :
    large η (pick x r (clip η x (2*r))) r := by
  obtain ⟨y,hy,hl⟩ := not_not.mp h
  have he : ∃ z, inside z x r ∧ large (clip η x (2*r)) z r :=
    ⟨y,hy,large_clip η x hy hl⟩
  rw [pick,dite_eq_left he]
  exact bigger (fun _ h => (clip_inside h).2) he.choose_spec.2 le_rfl

def scheme (d : ℕ) : Selector d where
  site u a η := pick u (a/32) (clip η u (2*(a/32)))
  close u a η i := (pick_near u _ _ i).trans (by omega)
  localize u a η ξ h := by
    apply congrArg (pick u (a/32))
    funext z
    unfold clip
    split
    next hz => exact h z (fun j => (hz j).trans (by omega))
    rfl

def wide (a b : ℕ) := 4 * max (a/32) (b/32)

theorem combine {η : Config d} {a b j : ℕ} (hj : 64 ≤ j) (hy : inside y x 1)
    (ha : j ≤ a) (ha' : a ≤ j+1) (hb : j ≤ b) (hb' : b ≤ j+1)
    (h₁ : ¬absent x (a/32) η) (h₂ : ¬absent y (b/32) η) (h₃ : ¬separated x (wide a b) η) :
    joint (scheme d) x y a b j η := by
  let u := (scheme d).site x a η
  let v := (scheme d).site y b η
  have hu : inside u x (a/32) := pick_near _ _ _
  have hv : inside v y (b/32) := pick_near _ _ _
  have hl : large η u (a/32) := picked h₁
  have hr : large η v (b/32) := picked h₂
  have he : v ∈ cluster (clip η x (2 * wide a b)) u := by
    by_contra hn
    apply h₃
    exact ⟨u,fun i => (hu i).trans (by unfold wide; omega),
      bigger (fun _ h => h) hl (by unfold wide;omega),
      v,concat hv hy (by unfold wide;omega),
      bigger (fun _ h => h) hr (by unfold wide;omega),hn⟩
  refine enlarge (η:=clip η x (2*wide a b)) (ξ:=trim η x j) ?_ u he
  intro z hz
  obtain ⟨hz,hf⟩ := clip_inside hz
  have ht : inside z x (j/2) := fun i => (hz i).trans (by unfold wide;omega)
  simp [trim,ht,hf]

#print axioms combine
end
end Links

module
public import OrdinaryLink
@[expose] public section

open Finset Ordered Unpin PinnedSource
open scoped Classical
namespace Links
noncomputable section
variable {n k d r t V : ℕ} {x y z : Site d} {e : Fin n ↪ Site d} (p : unitInterval)


def large (η : Config d) (x : Site d) (s : ℕ) :=
  ∃ y ∈ cluster η x, ∃ z ∈ cluster η x, s ≤ dist1 (y-z)

def clip (η : Config d) (u : Site d) (r : ℕ) : Config d :=
  fun z => if inside z u r then η z else false

theorem enlarge {η ξ : Config d} (h : ∀ z, η z = true → ξ z = true) (x : Site d) :
    cluster η x ⊆ cluster ξ x := by
  rintro y ⟨m,hm⟩
  have := BoxTransfer.shift_walk η ξ 0 (by simpa using h) x y m hm
  simp only [add_zero] at this
  exact ⟨_,this⟩

theorem bigger {η ξ : Config d} (h : ∀ z, η z = true → ξ z = true) (hx : large η x r)
    (hr : k ≤ r) : large ξ x k := by
  obtain ⟨y,hy,z,hz,hl⟩ := hx
  exact ⟨y,enlarge h x hy,z,enlarge h x hz,hr.trans hl⟩

theorem clip_inside {η : Config d} (h : clip η x r z = true) : inside z x r ∧ η z = true := by
  unfold clip at h
  split at h
  next he => exact ⟨he,h⟩
  contradiction

theorem first_open {η : Config d} (h : y ∈ cluster η x) : η x = true := by
  obtain ⟨m,hm⟩ := h
  induction m generalizing y with
  | zero => exact hm.1.symm ▸ hm.2
  | succ m ih =>
    obtain ⟨u,hu,_⟩ := hm.1
    exact ih hu

theorem near_step (h : y ∈ nbr x) : inside y x 1 := by
  obtain ⟨⟨i,b⟩,rfl⟩ := h
  intro j
  by_cases hj : j = i
  · subst j
    cases b <;> simp
  simp [Pi.single_eq_of_ne hj]

theorem one_norm (x y : Site d) : inside x y (dist1 (x-y)) := by
  intro j
  exact single_le_sum (f:=fun i => ((x-y) i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)

theorem retains (η : Config d) (u : Site d) (h : inside x u r) (hy : y ∈ cluster η x) :
    y ∈ cluster (clip η u (2*r)) x ∨ large (clip η u (2*r)) x r := by
  let ξ := clip η u (2*r)
  have hx : x ∈ cluster ξ x :=
    ⟨0,rfl,by simp only [ξ,clip,ite_eq_left (show inside x u (2*r) from
      fun j => (h j).trans (by omega)),first_open hy]⟩
  obtain ⟨m,hm⟩ := hy
  induction m generalizing y with
  | zero => exact Or.inl (hm.1 ▸ hx)
  | succ m ih =>
    obtain ⟨⟨z,hz,hn⟩,hop⟩ := hm
    rcases ih hz with h'|h'
    · by_cases he : inside y u (2*r)
      · obtain ⟨a,ha⟩ := h'
        exact Or.inl ⟨a+1,⟨z,ha,hn⟩,by simp [clip,he,hop]⟩
      refine Or.inr ⟨z,h',x,hx,?_⟩
      exact le_of_not_gt fun hl => he
        (concat (near_step hn) (concat (one_norm z x) h le_rfl) (by omega))
    exact Or.inr h'

theorem large_clip (η : Config d) (u : Site d) (h : inside x u r) (hx : large η x r) :
    large (clip η u (2*r)) x r := by
  obtain ⟨y,hy,z,hz,hl⟩ := hx
  rcases retains η u h hy with hy|hy
  · rcases retains η u h hz with hz|hz
    · exact ⟨y,hy,z,hz,hl⟩
    exact hz
  exact hy

#print axioms large_clip
end
end Links

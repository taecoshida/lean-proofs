module
public import RadialIndex
@[expose] public section

open Finset Ordered Unpin PinnedSource
open scoped Classical
namespace Links
noncomputable section
variable {n k d r t V : ℕ} {x y z : Site d} {e : Fin n ↪ Site d} (p : unitInterval)


def centerAt (x : Site d) (t : ℕ) : Site d :=
  fun i => min (t:ℤ) (max (-(t:ℤ)) (x i))
def scale (n t : ℕ) := min t (n-t)
def depth (n t : ℕ) := min t (n-1-t)
def active (k n t : ℕ) := k ≤ t ∧ t+k < n

theorem center_start (x : Site d) (t : ℕ) : inside (centerAt x t) 0 t := by
  intro i
  simp only [centerAt,Pi.zero_apply,sub_zero]
  omega

theorem center_end (x : Site d) (t : ℕ) : inside (centerAt x t) x (rad x-t) := by
  intro i
  have := coord x i
  simp only [centerAt]
  omega

theorem center_move (x : Site d) (t : ℕ) : inside (centerAt x (t+1)) (centerAt x t) 1 := by
  intro i
  simp only [centerAt,Nat.cast_add,Nat.cast_one]
  omega

theorem span (ht : active k n t) :
    k ≤ depth n t ∧ depth n t ≤ scale n t ∧ scale n t ≤ depth n t + 1 ∧
    depth n t ≤ scale n (t+1) ∧ scale n (t+1) ≤ depth n t + 1 := by
  unfold active at ht
  unfold scale depth
  omega

theorem earlier (ht : active k (rad x) t) (hy : inside y (centerAt x t) (depth (rad x) t / 2)) :
    rad y < rad x := by
  have hc := zero_center.mp (concat hy (center_start x t) le_rfl)
  unfold active at ht
  unfold depth at hc
  omega

theorem side (ht : active k (rad x) t) (hy : inside y (centerAt x t) (depth (rad x) t / 2))
    (hk : 1 ≤ k) {j : ℕ} (hj : depth (rad x) t ≤ j) :
    near y 0 j ∨ near y x j := by
  have hh := (span ht).1
  by_cases he : t ≤ rad x - 1 - t
  · exact Or.inl (concat hy (center_start x t) (by unfold depth at *; omega))
  exact Or.inr (concat hy (center_end x t) (by unfold depth at *; omega))

theorem classify {j : ℕ} (ht : active k n t) (hj : depth n t = j) :
    t = j ∨ t = n-1-j := by
  unfold active at ht
  unfold depth at hj
  omega

#print axioms earlier
#print axioms side
end
end Links

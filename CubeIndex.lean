module
public import GapTests
@[expose] public section

open Finset Ordered Unpin PinnedSource
open scoped Classical
namespace Links
noncomputable section
variable {n k d r t V : ℕ} {x y z : Site d} {e : Fin n ↪ Site d} (p : unitInterval)


def inside (x y : Site d) (r : ℕ) : Prop := ∀ j, (x j - y j).natAbs ≤ r
def rad (x : Site d) : ℕ := univ.sup fun i => (x i).natAbs

theorem coord (x : Site d) (i : Fin d) : (x i).natAbs ≤ rad x :=
  le_sup (f:=fun j => (x j).natAbs) (mem_univ i)

theorem radius_le : rad x ≤ r ↔ ∀ i, (x i).natAbs ≤ r := by
  simp [rad]

theorem zero_center : inside x 0 r ↔ rad x ≤ r := by
  simp [inside,radius_le]

theorem flip (h : inside x y r) : inside y x r := by
  intro j; have := h j;omega

theorem concat (h : inside x y r) (h' : inside y z k) (hr : r+k ≤ t) : inside x z t := by
  intro j; have := h j; have := h' j;omega

theorem capacity (e : Fin n ↪ Site d) {S : Finset (Fin n)}
    (h : ∀ i ∈ S, inside (e i) x r) : S.card ≤ (2*r+1)^d := by
  let f : S → (Fin d → Fin (2*r+1)) := fun i j =>
    ⟨(e i.val j - x j + r).toNat, by have := h _ i.property j; omega⟩
  have hi : Function.Injective f := by
    intro i u he
    apply Subtype.ext
    apply e.injective
    funext j
    have hl := h _ i.property j
    have hr := h _ u.property j
    have := congrArg Fin.val (congrFun he j)
    dsimp [f] at this
    omega
  simpa using Fintype.card_le_of_injective f hi

def volume (d k : ℕ) := (4*k+1)^d
def window (e : Fin n ↪ Site d) (k : ℕ) (i : Fin n) :=
  univ.filter fun j => inside (e j) (e i) (2*k)

theorem vol_pos (d k : ℕ) : 0 < volume d k := by unfold volume; positivity

theorem size (e : Fin n ↪ Site d) (k : ℕ) (i : Fin n) :
    (window e k i).card ≤ volume d k := by
  rw [volume,show 4*k = 2*(2*k) by omega]
  exact capacity (x:=e i) e fun _ hj => (mem_filter.mp hj).2

theorem overlap (e : Fin n ↪ Site d) (k : ℕ) (j : Fin n) :
    #{i | j ∈ window e k i} ≤ volume d k := by
  rw [volume,show 4*k = 2*(2*k) by omega]
  exact capacity (x:=e j) e fun _ hi => flip (mem_filter.mp (mem_filter.mp hi).2).2

theorem in_window (e : Fin n ↪ Site d) (k : ℕ) (i : Fin n) : i ∈ window e k i := by
  exact mem_filter.mpr ⟨mem_univ _,by simp [inside]⟩

#print axioms capacity
#print axioms overlap
end
end Links

module
public import Clipped
public import SourceReach
public import FirstFailure
@[expose] public section

open Finset Ordered Unpin PinnedSource
open scoped Classical
namespace Links
noncomputable section
variable {n k d r t V : ℕ} {x y z : Site d} {e : Fin n ↪ Site d} (p : unitInterval)


variable (s : Selector d)

def chosen (s : Selector d) (x : Site d) (t : ℕ) (η : Config d) :=
  s.site (centerAt x t) (scale (rad x) t) η

theorem begin_close (x : Site d) (k : ℕ) (η : Config d) : rad (chosen s x k η) ≤ 2*k := by
  apply zero_center.mp
  exact concat (s.close _ _ _) (center_start x k) (by unfold scale; omega)

theorem end_close (x : Site d) (k : ℕ) (η : Config d) :
    inside (chosen s x (rad x-k) η) x (2*k) :=
  concat (s.close _ _ _) (center_end _ _) (by unfold scale; omega)

theorem chain (h : Layout e r) (hk : 1 ≤ k) {i : Fin n} (hi : 2*k < rad (e i))
    (X : Cube n) (hs : good s k e i X = 1) (ht : k ≤ t) (ht' : t+k ≤ rad (e i)) :
    chosen s (e i) t (field e X) ∈ cluster (restored e (count n d k) X) 0 := by
  induction t, ht using Nat.le_induction with
  | base =>
    exact start_open h X (hi.le.trans (h.bound i)) (begin_close s _ _ _)
  | succ t ht ih =>
    have ha : active k (rad (e i)) t := ⟨ht,by omega⟩
    exact through (preserved h hk X ha _) (ih (by omega)) (success s hs ha)

theorem enter (h : Layout e r) (hk : 1 ≤ k) (i : Fin n) (hi : count n d k ≤ i.val)
    (X : Cube n) (hs : good s k e i X = 1) :
    i ∈ window e k i ∧ linked e (window e k i) ∧
      ∃ j ∈ window e k i, e j ∈ cluster (restored e (count n d k) X) 0 := by
  have hl : 2*k < rad (e i) := lt_of_not_ge fun h' => hi.not_gt (early h i h')
  let t := rad (e i)-k
  have hx := chain s h hk hl X hs (t:=t) (by unfold t;omega) (by unfold t;omega)
  have hc : rad (chosen s (e i) t (field e X)) ≤ r := by
    have hu := h.bound i
    exact zero_center.mp (concat (s.close _ _ _) (center_start (e i) t)
      (by unfold scale t; omega))
  obtain ⟨j,hj,he⟩ := locate h hl hc (end_close s (e i) k (field e X))
  exact ⟨in_window _ _ _,clipped h hl,j,hj,he.symm ▸ hx⟩

#print axioms chain
#print axioms enter
end
end Links

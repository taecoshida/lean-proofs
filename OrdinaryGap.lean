module
public import TwoEvents
public import RadialChain
@[expose] public section

open Finset Ordered Unpin PinnedSource
open scoped Classical
namespace Links
noncomputable section
variable {n k d r t V : ℕ} {x y z : Site d} {e : Fin n ↪ Site d} (p : unitInterval)


open BoxTransfer
variable (s : Selector d)

def radial_tests (h : Layout e r) (hk : 8 ≤ k) (ho : ordinary s k p) :
    Tests p point e (count n d k) (volume d k) (Fin r) where
  depth := Fin.val
  ε j := budget d j.val
  a := good s k e
  b := bad s k e
  W := window e k
  success _ _ := mark_bit _
  failure _ _ _ := mark_bit _
  support := support s h hk
  split := parts s h k
  nonneg _ := budget_pos _ _
  rare := rare p s h hk ho
  small := budget_sum d r
  size := size e k
  overlap := overlap e k
  enter := enter s h (by omega)

theorem boxes (hk : 8 ≤ k) (ho : ordinary s k p) (r : ℕ) :
    certified d r (volume d k) p := by
  obtain ⟨e,h⟩ := ranked d r
  exact Or.inr ⟨e,count _ d k,h.covers,h.order,min_le_right _ _,min_le_left _ _,
    Unit,Fin r,inferInstance,inferInstance,point,⟨radial_tests p s h hk ho⟩⟩

theorem gap_from_links (hd : 1 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (hk : 8 ≤ k) (ho : ordinary s k p) :
    ∃ a : ℝ, 0 < a ∧ (∀ r, 1 ≤ r → onBox d r p a) ∧
      ∀ S : Finset (Site d), S.Nonempty → a ≤ gap S p :=
  uniform_gap p hd hp hp' (vol_pos d k) (fun r _ => boxes p s hk ho r)

#print axioms radial_tests
#print axioms boxes
#print axioms gap_from_links
end
end Links

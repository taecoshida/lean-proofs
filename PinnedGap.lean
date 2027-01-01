module
public import ConnectionScale
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

/-- The two conclusions of Hexagon 2612.09049v1. The same constant
works for every cube and every nonempty finite set of pins on the lattice. -/
theorem pinned_gap (d : ℕ) (p : unitInterval) (hd : 2 ≤ d)
    (hp : 0 < p.val) (hu : p.val < 1) :
    (critical d < p.val → ∃ a : ℝ, 0 < a ∧
      (∀ r, 1 ≤ r → onBox d r p a) ∧
      ∀ S : Finset (Site d), S.Nonempty → a ≤ gap S p) ∧
    (theta d p = 0 → ∀ S : Finset (Site d), S.Nonempty → gap S p = 0) :=
  ⟨fun h => supercritical_gap hd h hu,
   fun ht S _ => zero_gap (by omega) S p hp hu ht⟩

/-- The supercritical direction with the finite-dimensional inequality
and the infinite-volume variational quotient written out explicitly. -/
theorem uniform_bound (d : ℕ) (p : unitInterval) (hd : 2 ≤ d)
    (hc : critical d < p.val) (hu : p.val < 1) :
    ∃ a : ℝ, 0 < a ∧
      (∀ r, 1 ≤ r → ∃ e : Fin (Ordered.m d r) ↪ Site d,
        Set.range e = freeBox d r ∧ ∀ g, a * box_variance p g ≤ box_energy p e g) ∧
      ∀ S : Finset (Site d), S.Nonempty →
        a ≤ sInf {b : ℝ | ∃ f : Config d → ℝ, Cylinder f ∧ 0 < variance S p f ∧
          energy S p f / variance S p f = b} :=
  supercritical_gap hd hc hu

end
end Shore
#print axioms Shore.pinned_gap
#print axioms Shore.uniform_bound

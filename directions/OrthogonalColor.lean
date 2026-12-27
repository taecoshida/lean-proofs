import IntegralDirections
open Projectivization
namespace KSProbe.Axes

theorem characterization (p : Dir) : p ∈ S36 ↔ turns p ∈ Gam := by
  refine ⟨rot_mem_Gam p, fun h => ?_⟩
  obtain ⟨v,hv⟩ := inverse _ h (invol p)
  exact (unique hv) ▸ v.property

theorem product {p q : Dir} (h : orthogonal p q) :
    turns p * turns q = turns (cross p q) := by
  have ne : p ≠ q := by
    rintro rfl
    exact dot_self_ne_zero p.rep_ne_zero ((orth_iff _ _).mp h)
  exact Subtype.ext (rotM_mul p.rep_ne_zero q.rep_ne_zero (cross p q).rep_ne_zero
    ((orth_iff _ _).mp h) ((orth_iff _ _).mp (orthogonal_cross_left ne))
    ((orth_iff _ _).mp (orthogonal_cross_right ne)))

theorem cross_closed (p q : S36) (h : orthogonal p.val q.val) : cross p.val q.val ∈ S36 := by
  rw [characterization,← product h]
  exact Gam.mul_mem (rot_mem_Gam _ p.property) (rot_mem_Gam _ q.property)

theorem pair_rule (c : S36 → Fin 2)
    (hc : ∀ p q r : S36, orthogonal p.val q.val → orthogonal p.val r.val →
      orthogonal q.val r.val → (c p : ℕ) + (c q : ℕ) + (c r : ℕ) = 1)
    (p q : S36) (h : orthogonal p.val q.val) : (c p : ℕ) + (c q : ℕ) ≤ 1 := by
  have ne : p.val ≠ q.val := fun he =>
    dot_self_ne_zero q.val.rep_ne_zero ((orth_iff _ _).mp (he ▸ h : orthogonal q.val q.val))
  have he := hc p q ⟨_,cross_closed p q h⟩ h (orthogonal_cross_left ne) (orthogonal_cross_right ne)
  omega

end KSProbe.Axes
#print axioms KSProbe.Axes.characterization
#print axioms KSProbe.Axes.cross_closed
#print axioms KSProbe.Axes.pair_rule

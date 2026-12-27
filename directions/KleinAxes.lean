import Dictionary

/-! Unordered triples are sets in projective space. Klein groups are actual
    subgroups of the rational rotation group contained in Γ. -/
namespace KSProbe.Axes
noncomputable section
open scoped Classical
abbrev Klein := {H : Subgroup SO3 // H ≤ Gam ∧ IsKleinFour H}
abbrev Triples := {S : Set S36 // S.ncard = 3 ∧
  S.Pairwise (fun p q => Projectivization.orthogonal p.1 q.1)}

def axes (H : Klein) : Set S36 := {p | turns p.1 ∈ H.1}

theorem square (H : Klein) {g : SO3} (hg : g ∈ H.1) : g * g = 1 := by
  let _ : IsKleinFour H.val := H.2.2
  exact congrArg Subtype.val (IsKleinFour.mul_self (⟨g,hg⟩ : H.val))

theorem axis_member (H : Klein) {g : SO3} (hg : g ∈ H.1) (hn : g ≠ 1) :
    ∃ p : S36, p ∈ axes H ∧ turns p.1 = g := by
  obtain ⟨p,e⟩ := inverse g (H.2.1 hg) ⟨hn,square H hg⟩
  exact ⟨p,show turns p.1 ∈ H.1 from e.symm ▸ hg,e⟩

theorem three_axes (H : Klein) : (axes H).ncard = 3 := by
  have hc : Nat.card H.val = 4 := H.2.2.card_four
  let _ : Finite H.val := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite H.val
  let F : axes H → {x : H.val // x ≠ 1} :=
    fun p => ⟨⟨turns p.1.1,p.2⟩,fun h => (invol p.1.1).1 (congrArg Subtype.val h)⟩
  have hf : Function.Bijective F := by
    constructor
    · intro p q e
      exact Subtype.ext (Subtype.ext (unique (congrArg (fun x => x.val.val) e)))
    · rintro ⟨⟨g,hg⟩,hn⟩
      obtain ⟨p,hp,e⟩ := axis_member H hg (fun h => hn (Subtype.ext h))
      exact ⟨⟨p,hp⟩,Subtype.ext (Subtype.ext e)⟩
  rw [← Nat.card_coe_set_eq,Nat.card_congr (Equiv.ofBijective F hf), Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl (fun x : H.val => x = 1)]
  rw [Nat.card_eq_fintype_card] at hc
  simp [hc]

def triple (H : Klein) : Triples := by
  refine ⟨axes H,three_axes H,?_⟩
  intro p hp q hq hn
  exact (commute (fun e => hn (Subtype.ext e))).mpr
    (comm_of_sq (invol _).2 (invol _).2 (square H (H.val.mul_mem hp hq)))

theorem triple_injective : Function.Injective triple := by
  have le (H K : Klein) (h : triple H = triple K) : H.val ≤ K.val := by
    intro g hg
    by_cases he : g = 1
    · rw [he]; exact K.val.one_mem
    obtain ⟨p,hp,rfl⟩ := axis_member H hg he
    have hh : p ∈ (triple H).val := hp
    rw [h] at hh
    exact hh
  exact fun H K h => Subtype.ext (le_antisymm (le H K h) (le K H h.symm))

end
end KSProbe.Axes
#print axioms KSProbe.Axes.three_axes
#print axioms KSProbe.Axes.triple_injective

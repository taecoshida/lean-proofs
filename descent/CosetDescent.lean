import FlagUniqueness
open Matrix
open scoped Classical
namespace KSProbe.BT.Independent
noncomputable section


def level : CV → ℕ
  | .inl a => 2 * length a
  | .inr m => midpointLength m

theorem unequal {a : Old} {m : Mid} (h : touches a m) : 2 * length a ≠ midpointLength m := by
  obtain ⟨b,k,hne,hl⟩ := other h
  rw [mid_sum h k hne]
  omega

theorem lower (x : CV) (hx : x ≠ rootV) :
    ∃ y, cosetGraph.Adj x y ∧ level y < level x := by
  rcases x with a|m
  · have hn : phi a ≠ origin := by
      rw [← phi_origin]
      exact fun h => hx (congrArg Sum.inl (phi.injective h))
    obtain ⟨x,h,hl⟩ := decreases hn
    obtain ⟨b,rfl⟩ := phi.surjective x
    obtain ⟨hne,m,ha,hb⟩ := (neighbor_iff a b).mp h
    refine ⟨.inr m,ha,?_⟩
    change midpointLength m < 2 * length a
    change length b < length a at hl
    rw [mid_sum ha hb hne.symm]
    omega
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective m
  have ha : touches (g:Old) (g:Mid) := (neighbors_mid _ _).mpr (Or.inl rfl)
  have hb : touches ((g*zG:Gam):Old) (g:Mid) := (neighbors_mid _ _).mpr (Or.inr rfl)
  have he := mid_sum ha hb (ends_ne g)
  rcases lt_or_gt_of_ne (ends_length g) with h|h
  · exact ⟨.inl (g:Old),ha,by simp only [level,he];omega⟩
  exact ⟨.inl ((g*zG:Gam):Old),hb,by simp only [level,he];omega⟩

theorem low_old {a : Old} {m n : Mid} (hm : touches a m) (hn : touches a n)
    (h₁ : midpointLength m < 2 * length a) (h₂ : midpointLength n < 2 * length a) : m = n := by
  obtain ⟨b,hb,hn₁,_⟩ := other hm
  obtain ⟨c,hc,hn₂,_⟩ := other hn
  rw [mid_sum hm hb hn₁] at h₁
  rw [mid_sum hn hc hn₂] at h₂
  have hy := (neighbor_iff a b).mpr ⟨hn₁.symm,_,hm,hb⟩
  have hz := (neighbor_iff a c).mpr ⟨hn₂.symm,_,hn,hc⟩
  have he : b = c := phi.injective (only_lower hy hz
    (show length b < length a by omega) (show length c < length a by omega))
  subst c
  exact one_mid hm hb hn₁ hn hc

theorem low_mid {a b : Old} {m : Mid} (ha : touches a m) (hb : touches b m)
    (h₁ : 2 * length a < midpointLength m) (h₂ : 2 * length b < midpointLength m) : a = b := by
  by_contra hn
  have := mid_sum ha hb hn
  omega

theorem coset_is_tree : cosetGraph.IsTree := by
  refine isTree_of_height level rootV ?_ lower ?_
  · rintro (a|m) (b|n) h
    · exact (not_adj_inl h).elim
    · exact unequal h
    · exact (unequal h.symm).symm
    exact (not_adj_inr h).elim
  rintro (a|a) (b|b) (c|c) h k hl hl' <;>
    first | exact (not_adj_inl h).elim | exact (not_adj_inl k).elim |
      exact (not_adj_inr h).elim | exact (not_adj_inr k).elim |
      exact congrArg Sum.inr (low_old h k hl hl') |
      exact congrArg Sum.inl (low_mid h.symm k.symm hl hl')

#print axioms coset_is_tree
end
end KSProbe.BT.Independent

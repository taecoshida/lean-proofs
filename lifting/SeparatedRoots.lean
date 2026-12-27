import LocalBall
/-! Disjoint balls and the separated-root bound from Section 5. -/
open Finset Polynomial
namespace PteEleven.Lifting
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem disjoint_balls (x y : ℤ) (u v : ℤ_[p]) (k l : ℕ) (h : x ≠ y)
    (hk : padicValInt p (x-y) < k) (hl : padicValInt p (y-x) < l) :
    (x:ℤ_[p]) + (p:ℤ_[p])^k * u ≠ (y:ℤ_[p]) + (p:ℤ_[p])^l * v := by
  let t := padicValInt p (x-y) + 1
  have he : padicValInt p (y-x) = padicValInt p (x-y) := by
    unfold padicValInt
    rw [← neg_sub x y,Int.natAbs_neg]
  have zero {n : ℕ} (hn : t ≤ n) : (p:ZMod (p^t))^n = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p hn)
  intro eq
  have hh := congrArg (PadicInt.toZModPow t) eq
  simp only [map_add,map_mul,map_pow,map_intCast,map_natCast,zero hk,
    zero (show t ≤ l by unfold t; omega),zero_mul,add_zero] at hh
  have hd : (p:ℤ)^t ∣ x-y := by
    rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
    exact hh
  exact Nat.not_succ_le_self _ (((padicValInt_dvd_iff _ _).mp hd).resolve_left (sub_ne_zero.mpr h))

theorem separated_roots {I : Type} [Fintype I] [DecidableEq I] (a : I → ℤ) (c : ℤ)
    (ha : Function.Injective a) (h : ∀ i, D p a i + delta p a i < padicValInt p c) :
    ∃ z : I → ℤ_[p], Function.Injective z ∧ ∀ i, (∏ j, (z i - a j)) = (c:ℤ_[p]) := by
  choose w hw using fun i => ball a c i ha (h i)
  refine ⟨fun i => a i + (p:ℤ_[p])^radius p a c i * w i,?_,hw⟩
  intro i j hij
  by_contra hne
  exact disjoint_balls _ _ _ _ _ _ (ha.ne hne) (separated a c i j (h i) (Ne.symm hne))
    (separated a c j i (h j) hne) hij

theorem eleven (a : Fin 11 → ℤ) (c : ℤ) (ha : Function.Injective a)
    (h : ∀ i, D p a i + delta p a i < padicValInt p c) : splitsAt p (List.ofFn a) c := by
  obtain ⟨z,hz,he⟩ := separated_roots a c ha h
  let A := (List.ofFn a : Multiset ℤ).map (Int.cast : ℤ → ℤ_[p])
  let G := rootPoly A - C (c:ℤ_[p])
  have ha' : A.card = 11 := by simp [A]
  have hd : G.natDegree = 11 := by unfold G; rw [natDegree_sub_C,rootPoly_natDegree,ha']
  have hm : G.Monic := by
    have hh := (rootPoly_monic A).coeff_natDegree
    rw [rootPoly_natDegree,ha'] at hh
    rw [Monic,leadingCoeff,hd]
    simp only [G,coeff_sub,coeff_C,ite_eq_right (show (11:ℕ) ≠ 0 by decide),sub_zero,hh]
  let B := univ.val.map z
  have hb : B.card = 11 := by simp [B]
  have hr : B ≤ G.roots := by
    rw [Multiset.le_iff_subset (univ.nodup.map hz)]
    intro x hx
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
    rw [mem_roots hm.ne_zero,IsRoot]
    unfold G A rootPoly
    rw [← Fin.univ_val_map,Multiset.map_map,Multiset.map_map,← prod_eq_multiset_prod,eval_sub,
      eval_prod,eval_C]
    simpa using sub_eq_zero.mpr (he i)
  have heq : B = G.roots := Multiset.eq_of_le_of_card_le hr (by
    rw [hb,← hd]; exact card_roots' _)
  refine ⟨B,hb,univ.nodup.map hz,?_⟩
  have he' : rootPoly B = G := by
    rw [heq,rootPoly]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by rw [← heq,hb,hd])
  rw [he']
  change rootPoly A - (rootPoly A - C (c:ℤ_[p])) = _
  ring
end
end PteEleven.Lifting
#print axioms PteEleven.Lifting.disjoint_balls
#print axioms PteEleven.Lifting.separated_roots
#print axioms PteEleven.Lifting.eleven

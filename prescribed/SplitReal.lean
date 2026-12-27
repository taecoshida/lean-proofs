import RealRoots

/-! Exhaust the roots of the monic polynomial by the located roots.
A rational root would be integral, hence at the center of its interval. -/
namespace PteEleven
open Finset Polynomial

def realSplit (A : Multiset ℤ) (c : ℤ) :=
  ∃ B : Multiset ℝ, B.card = 11 ∧ B.Nodup ∧
    rootPoly (A.map (Int.cast : ℤ → ℝ)) - rootPoly B = C (c:ℝ)

def noRational (A : Multiset ℤ) (c : ℤ) :=
  ∀ r : ℚ, aeval r (rootPoly A - C c) ≠ 0

variable {a : Tuple11} {c : ℤ}

theorem monic_shift {R : Type*} [CommRing R] [Nontrivial R] {A : Multiset R} (h : A.card = 11)
    (t : R) : (rootPoly A - C t).Monic := by
  have hh := (rootPoly_monic A).coeff_natDegree
  rw [rootPoly_natDegree,h] at hh
  rw [Monic,leadingCoeff,natDegree_sub_C,rootPoly_natDegree,h,coeff_sub,coeff_C,
    ite_eq_right (by decide : (11:ℕ) ≠ 0),sub_zero,hh]

theorem real_places (ha : spaced a c) (hc : c ≠ 0) :
    (List.ofFn a : Multiset ℤ).Nodup ∧ realSplit (List.ofFn a) c ∧ noRational (List.ofFn a) c := by
  have hm : StrictMono a := by
    intro i j hij
    linarith [ha i j hij,abs_nonneg c]
  have hlen : (List.ofFn a : Multiset ℤ).card = 11 := by rw [Multiset.coe_card,List.length_ofFn]
  have hl : ((List.ofFn a : Multiset ℤ).map (Int.cast : ℤ → ℝ)).card = 11 := by
    rw [Multiset.card_map,hlen]
  have hmon : (realPoly a c).Monic := monic_shift hl _
  have hdeg : (realPoly a c).natDegree = 11 := by
    rw [realPoly,natDegree_sub_C,rootPoly_natDegree,hl]
  choose z hz h₁ h₂ using locate ha
  have hinj : Function.Injective z := by
    intro i j he; by_contra hne
    rcases gap ha hne with h|h
    · linarith [h₁ j,h₂ i,abs_nonneg (c:ℝ)]
    · linarith [h₁ i,h₂ j,abs_nonneg (c:ℝ)]
  let B := univ.val.map z
  have hB : B.card = 11 := by simp [B]
  have hn : B.Nodup := univ.nodup.map hinj
  have hroots : B = (realPoly a c).roots := by
    refine Multiset.eq_of_le_of_card_le ?_ ?_
    · rw [Multiset.le_iff_subset hn]
      intro y hy
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hy
      exact (mem_roots hmon.ne_zero).mpr (hz i)
    · rw [hB,← hdeg]; exact card_roots' _
  refine ⟨?_,⟨B,hB,hn,?_⟩,?_⟩
  · rw [← Fin.univ_val_map]; exact univ.nodup.map hm.injective
  · have hprod : rootPoly B = realPoly a c := by
      rw [hroots]
      exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by rw [← hroots,hB,hdeg])
    rw [hprod,realPoly]; ring
  · intro r hr
    obtain ⟨b,hb⟩ := isInteger_of_is_root_of_monic (monic_shift hlen c) hr
    have he : (b:ℚ) = r := hb
    rw [← he,aeval_def,eval₂_at_intCast] at hr
    have hb0 : (rootPoly (List.ofFn a : Multiset ℤ) - C c).eval b = 0 := by
      apply (algebraMap ℤ ℚ).injective_int
      rw [map_zero]; simpa only [Int.cast_id] using hr
    have hbr : (b:ℝ) ∈ B := by
      rw [hroots,mem_roots hmon.ne_zero,IsRoot]
      have e : realPoly a c = (rootPoly (List.ofFn a : Multiset ℤ) - C c).map (Int.castRingHom ℝ) := by
        rw [Polynomial.map_sub,rootPoly_map,map_C]; rfl
      rw [e,eval_map,eval₂_at_intCast]
      simpa using congrArg (Int.castRingHom ℝ) hb0
    obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hbr
    have h1 : a i - 1 < b := by exact_mod_cast (show (a i:ℝ)-1 < (b:ℝ) from (h₁ i).trans_eq hi)
    have h2 : b < a i + 1 := by exact_mod_cast (show (b:ℝ) < (a i:ℝ)+1 from hi.symm.trans_lt (h₂ i))
    have hb' : b ∈ (List.ofFn a : Multiset ℤ) := by
      rw [← Fin.univ_val_map]
      exact Multiset.mem_map.mpr ⟨i,by simp,by omega⟩
    rw [eval_sub,rootPoly_eval_mem hb',eval_C,zero_sub,neg_eq_zero] at hb0
    exact hc hb0
end PteEleven
#print axioms PteEleven.real_places

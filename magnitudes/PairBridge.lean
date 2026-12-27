import CriticalSupport
import CompactPair
import HexMin.RatForm

/-! Relate the core-only presentation of circuits to the rational
one-dimensional kernel in the pinned line-sum project. -/
namespace HexMin
open Finset
variable {q D r s : ℕ}

theorem upd_eq (x : Pt D q) (i : Fin D) (t : Fin q) :
    upd x i t = Function.update x i t := by
  funext j
  by_cases h : j = i <;> simp [upd,h]

theorem lines_of_ker {g : Arr D q} (hg : InKer g) : GQ.Lines g := by
  intro i x
  have e := hg i x
  unfold lineSum at e
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] at e
  simpa only [upd_eq] using e

theorem circuit_bridge {f : Arr D q} (hf : IsCircuit f) :
    GQ.Circuit (fun x => (f x:ℚ)) := by
  obtain ⟨hk,⟨p,hp⟩,hm⟩ := (isCircuit_iff_rat f).mp hf
  have hl := lines_of_ker hk
  have hl' : GQ.Lines (fun x => (f x:ℚ)) := by
    intro i x
    simpa only [Int.cast_sum,Int.cast_zero] using congrArg (fun t : ℤ => (t:ℚ)) (hl i x)
  have hp' : (f p:ℚ) ≠ 0 := by exact_mod_cast hp
  refine ⟨hl',fun e => hp' (congrFun e p),?_⟩
  intro g hg hs
  let k : ℚ := g p / f p
  let h : Pt D q → ℚ := fun x => g x - k * f x
  have h0 : h p = 0 := by simp [h,k,div_mul_cancel₀ _ hp']
  have hL : ∀ i x, lineSumQ h i x = 0 := by
    intro i x
    unfold lineSumQ
    rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
    simp only [h,upd_eq,sum_sub_distrib,← mul_sum,hg i x,hl' i x,mul_zero,sub_zero]
  refine ⟨k,fun x => sub_eq_zero.mp ?_⟩
  change h x = 0
  by_contra hx
  apply hm h hL ⟨x,hx⟩ _ p hp h0
  intro y hy e
  have hy' := hs y (by simp [e])
  exact hy (by simp [h,hy',e])

theorem profile_of_pair {g : Arr 3 q} (hg : ExactPair g r s) :
    GQ.Profile (r:ℤ) (s:ℤ) g := by
  obtain ⟨hc,hp,⟨⟨u,_,hu⟩,hu'⟩,⟨⟨v,_,hv⟩,hv'⟩,_⟩ := hg
  refine ⟨lines_of_ker hc.1,circuit_bridge hc,?_,⟨v,by rw [← Int.natCast_natAbs,hv]⟩,
    ⟨u,by rw [← Int.natCast_natAbs,hu]⟩,?_⟩
  · intro d hd
    have he := hp d.natAbs (fun x => Int.natAbs_dvd_natAbs.mp (by
      rw [Int.natAbs_natCast]; exact Int.natAbs_dvd_natAbs.mpr (hd x)))
    exact Int.isUnit_iff.mpr (by omega)
  · intro x
    by_cases h : g x = 0
    · exact Or.inl h
    right; rw [← Int.natCast_natAbs]; exact ⟨by exact_mod_cast hv' x h,by exact_mod_cast hu' x⟩

theorem compact_support {r : ℕ} (hr : 2 ≤ r) (hq : 2*r+1 ≤ q) :
    ∃ g : Arr 3 q, GQ.Profile (r:ℤ) ((r:ℤ)+1) g ∧
      (univ.filter fun x => g x ≠ 0).card ≤ 36*r-16 := by
  obtain ⟨g,l,hg,hl,hcov⟩ := compact_pair hr hq
  refine ⟨g,by simpa using profile_of_pair hg,?_⟩
  refine le_trans ?_ (l.toFinset_card_le.trans hl)
  apply card_le_card_of_injOn (fun x : Pt 3 q => [(x 0).val,(x 1).val,(x 2).val])
  · exact fun x hx => List.mem_toFinset.mpr (hcov x (mem_filter.mp hx).2)
  · intro x _ y _ h
    simp only [List.cons.injEq,and_true] at h
    funext i; apply Fin.ext
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2

end HexMin
#print axioms HexMin.circuit_bridge
#print axioms HexMin.compact_support

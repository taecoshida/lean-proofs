module
public import Coker
public import RankChange
@[expose] public section


/-! A boundary is determined by its coordinates off the root. -/
open Finset Module
namespace HomotopyTypes
variable {V : Type} [LinearOrder V] [Fintype V] [OrderBot V] {T : Set (Finset V)}

theorem root_rank (hT : IsComplex T) (d : ℕ) (K : Type) [Field K] :
    finrank K ((topBoundary hT d).baseChange K).range ≤ (Fintype.card V - 1).choose d := by
  let f := topBoundary hT d
  let p := (proj (V:=V) d).comp ((chains T d).subtype.comp f.range.subtype)
  have hi : Function.Injective p := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨u,hu⟩ := z.property
    have he : boundary u.val = z.val.val := congrArg Subtype.val hu
    have hc : boundary z.val.val = 0 := by rw [← he,boundary_boundary]
    apply Subtype.ext
    apply Subtype.ext
    change z.val.val = 0
    rw [cycle_eq hc]
    apply sum_eq_zero
    intro q hq
    have hq0 : z.val.val q = 0 := by
      by_cases hh : q.card = d
      · exact congrFun hz ⟨q,row_iff.mpr ⟨(mem_filter.mp hq).2,hh⟩⟩
      by_contra hn
      exact hh (z.val.property q hn).2
    rw [hq0,zero_smul]
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi,Fintype.card_coe,rows,card_powersetCard,card_erase_of_mem (mem_univ _),
      card_univ] at hh
  have he : f.baseChange K = (f.range.subtype.baseChange K).comp (f.rangeRestrict.baseChange K) := by
    rw [← LinearMap.baseChange_comp,LinearMap.subtype_comp_rangeRestrict]
  change finrank K (f.baseChange K).range ≤ _
  rw [he]
  refine le_trans (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)) ?_
  refine (LinearMap.finrank_range_le _).trans ?_
  rwa [Module.finrank_baseChange]
end HomotopyTypes
#print axioms HomotopyTypes.root_rank

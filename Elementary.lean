module
public import IncidenceLoss
public import RootRank
public import Minima
@[expose] public section


/-! The elementary abelian side of separation, simultaneously for
both vertex minima and with no bound on the number of top faces. -/
open Finset Module TensorProduct RankGap
namespace HomotopyTypes
variable {V : Type} [LinearOrder V] [Fintype V] [OrderBot V] {T : Set (Finset V)}
variable {d : ℕ}

theorem generator_bound (hT : IsComplex T) (hd : 6 ≤ d) (p : ℕ) [Fact p.Prime] :
    (finrank (ZMod p) (ZMod p ⊗[ℤ] Torsion T d):ℝ) ≤
      (1 - alpha (d+1)) * (Fintype.card V - 1).choose d := by
  have hc := boundary_comparison hT hd (ZMod p)
  have hr : (finrank ℚ ((topBoundary hT d).baseChange ℚ).range:ℝ) ≤
      (Fintype.card V - 1).choose d := by exact_mod_cast root_rank hT d ℚ
  have ha : 0 ≤ 1 - alpha (d+1) := by unfold alpha; split_ifs <;> norm_num
  obtain ⟨e⟩ := torsion_coker hT d
  have he := RankChange.rank_loss (topBoundary hT d) (ZMod p)
  rw [← (LinearEquiv.baseChange ℤ (ZMod p) _ _ e).finrank_eq] at he
  have he' := congrArg Nat.cast (α:=ℕ) (β:=ℝ) he
  rw [Nat.cast_add] at he'
  linarith only [hc,he',mul_le_mul_of_nonneg_left hr ha]

theorem elementary_bound (hT : IsComplex T) (hd : 6 ≤ d) {p r : ℕ} [Fact p.Prime]
    (e : Torsion T d ≃+ (Fin r → ZMod p)) :
    (r:ℝ) ≤ (1 - alpha (d+1)) * (Fintype.card V - 1).choose d := by
  let L := LinearMap.liftBaseChange (ZMod p) e.toIntLinearEquiv.toLinearMap
  have hs : Function.Surjective L := by
    intro y
    refine ⟨(1:ZMod p) ⊗ₜ[ℤ] (e.symm y),?_⟩
    unfold L
    rw [LinearMap.liftBaseChange_tmul,one_smul]
    exact e.apply_symm_apply y
  have hh := LinearMap.finrank_le_finrank_of_surjective hs
  rw [finrank_pi,Fintype.card_fin] at hh
  exact (Nat.cast_le.mpr hh).trans (generator_bound hT hd p)

end HomotopyTypes

namespace VertexCost
open HomotopyTypes
variable {n r d p : ℕ} [Fact p.Prime]
theorem elementary_admits (hd : 6 ≤ d) (h : admits d (Fin r → ZMod p) n) :
    (r:ℝ) ≤ (1 - RankGap.alpha (d+1)) * (n-1).choose d := by
  obtain ⟨T,⟨ht,_,_,F,_,hf⟩,⟨e⟩⟩ := h
  have hn : d + 1 ≤ n := by simpa only [hf,Fintype.card_fin] using F.card_le_univ
  have : NeZero n := ⟨by omega⟩
  simpa only [Fintype.card_fin] using elementary_bound ht hd e

theorem elementary_minima (hd : 6 ≤ d) (p r : ℕ) [Fact p.Prime] [NeZero r] :
    (r:ℝ) ≤ (1 - RankGap.alpha (d+1)) * (ordinary d (Fin r → ZMod p) - 1).choose d ∧
    (r:ℝ) ≤ (1 - RankGap.alpha (d+1)) * (tree d (Fin r → ZMod p) - 1).choose d := by
  obtain ⟨h1,h2,_⟩ := minima (Fin r → ZMod p) (show 2 ≤ d by omega)
  exact ⟨elementary_admits hd h1,elementary_admits hd (tree_admits _ h2)⟩
end VertexCost
#print axioms HomotopyTypes.generator_bound
#print axioms HomotopyTypes.elementary_bound
#print axioms VertexCost.elementary_minima

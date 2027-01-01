module
public import RankChange
public import Coker
@[expose] public section


open TensorProduct Module
namespace RankChange
noncomputable section

theorem torsion_rational (A : Type) [AddCommGroup A] :
    finrank ℚ (ℚ ⊗[ℤ] ↥(Tor A)) = 0 := by
  have : Subsingleton (ℚ ⊗[ℤ] ↥(Tor A)) := by
    apply subsingleton_of_forall_eq 0
    intro x
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [hx,hy,add_zero]
    | tmul q v =>
      obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff _).mp v.property
      have hn : (a.val : ℚ) ≠ 0 := by exact_mod_cast (nonZeroDivisors.ne_zero a.property)
      have hv : a.val • v = 0 := Subtype.ext ha
      calc
        q ⊗ₜ[ℤ] v = (a.val • (q / a.val)) ⊗ₜ[ℤ] v := by rw [zsmul_eq_mul,mul_div_cancel₀ _ hn]
        _ = 0 := by rw [TensorProduct.smul_tmul,hv,tmul_zero]
  exact finrank_zero_of_subsingleton

/-- Extension to any field, in particular every prime characteristic. -/
theorem rank_loss {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ B] [Module.Free ℤ B] (f : A →ₗ[ℤ] B) (K : Type) [Field K] :
    finrank K (K ⊗[ℤ] ↥(Tor (B ⧸ f.range))) + finrank K (f.baseChange K).range =
      finrank ℚ (f.baseChange ℚ).range := by
  have hf := rank_formula K f
  have hq := rank_formula ℚ f
  have sf := dimension_split (B ⧸ f.range) K
  have sq := dimension_split (B ⧸ f.range) ℚ
  rw [torsion_rational] at sq
  rw [Module.finrank_baseChange (M':=B)] at hf hq
  omega
end
end RankChange

namespace HomotopyTypes
open RankChange
variable {V : Type} [LinearOrder V] [Fintype V] {T : Set (Finset V)}

theorem boundary_rank_loss (hT : IsComplex T) (d : ℕ) (p : ℕ) [Fact p.Prime] :
    finrank (ZMod p) (ZMod p ⊗[ℤ] Torsion T d) =
      finrank ℚ ((topBoundary hT d).baseChange ℚ).range -
      finrank (ZMod p) ((topBoundary hT d).baseChange (ZMod p)).range := by
  obtain ⟨e⟩ := torsion_coker hT d
  rw [(LinearEquiv.baseChange ℤ (ZMod p) _ _ e).finrank_eq,
    ← rank_loss (topBoundary hT d) (ZMod p),Nat.add_sub_cancel]
end HomotopyTypes
#print axioms RankChange.rank_loss
#print axioms HomotopyTypes.boundary_rank_loss

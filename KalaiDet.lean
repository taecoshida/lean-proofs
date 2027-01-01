module
public import GramIdentity
public import TwoRoots
public import MinorSum
@[expose] public section


/-! Determinant of the complete reduced boundary Gram matrix. -/
open Matrix Finset HomotopyTypes
namespace Kalai
noncomputable section
variable (V : Type) [LinearOrder V] [Fintype V] [OrderBot V] (d : ℕ)

theorem row_count : Fintype.card (Row V d) = (Fintype.card V - 1).choose d := by
  rw [Fintype.card_coe,rows,card_powersetCard,card_erase_of_mem (mem_univ _),card_univ]

omit [LinearOrder V] [OrderBot V] in
theorem col_count : Fintype.card (Col V d) = (Fintype.card V).choose (d+1) := by
  rw [Fintype.card_coe,tops,card_powersetCard,card_univ]

theorem choose_trace (n d : ℕ) (hd : d+1 ≤ n) (hn : 2 ≤ n) :
    ((n-1).choose d:ℝ) * ((n-d:ℕ):ℝ) =
      (n-1).choose d + ((n-2).choose d:ℝ) * ((n:ℝ)-1) := by
  have h := Nat.choose_mul_succ_eq (n-2) d
  rw [show n-2+1 = n-1 by omega] at h
  have h' := congrArg (Nat.cast : ℕ → ℝ) h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show d ≤ n-1 by omega),
    Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one] at h'
  rw [Nat.cast_sub (show d ≤ n by omega)]
  linarith

theorem gram_det (hd : d+1 ≤ Fintype.card V) (hn : 2 ≤ Fintype.card V) :
    (M V d).det = (Fintype.card V:ℤ)^((Fintype.card V - 2).choose d) := by
  let B := (M V d).map (Int.cast : ℤ → ℝ)
  have hb : B.IsHermitian := by
    change Bᴴ = B
    ext i j
    simp [B,M,Matrix.mul_apply,mul_comm]
  have he : B * B = (Fintype.card V:ℝ) • B +
      (B - (Fintype.card V:ℝ) • (1:Matrix (Row V d) (Row V d) ℝ)) := by
    ext i j
    have h := congrArg (Int.cast : ℤ → ℝ) (gram_quad i j)
    simpa [B,Matrix.mul_apply,Matrix.one_apply] using h
  have ht : B.trace = Fintype.card (Row V d) +
      (((Fintype.card V - 2).choose d):ℝ) * ((Fintype.card V:ℝ)-1) := by
    simp only [B,trace,diag_apply,map_apply,gram_diag,Int.cast_natCast,
      sum_const,card_univ,nsmul_eq_mul,row_count]
    exact choose_trace _ _ hd hn
  have h := det_of_two_roots hb (by exact_mod_cast (show 1 < Fintype.card V from hn)) he _ ht
  apply Int.cast_injective (α:=ℝ)
  rw [Int.cast_det,Int.cast_pow,Int.cast_natCast]; exact h

theorem kalai_ordered (hd : d+1 ≤ Fintype.card V) (hn : 2 ≤ Fintype.card V) :
    (∑ c : Row V d → Col V d, ((A V d).submatrix id c).det ^ 2) =
    ((Fintype.card V - 1).choose d).factorial *
      (Fintype.card V:ℤ)^((Fintype.card V - 2).choose d) := by
  rw [ordered_squares,row_count,← gram_det V d hd hn]; rfl
end
end Kalai
#print axioms Kalai.gram_det
#print axioms Kalai.kalai_ordered

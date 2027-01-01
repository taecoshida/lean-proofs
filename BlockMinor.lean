module
public import CopyEntries
@[expose] public section

open Finset HomotopyTypes Kalai Nibble.Blocks
open scoped Classical
namespace Assembly
noncomputable section
variable {m d k : ℕ}


open Matrix
variable {P : Finset (Level m k)}
variable (hp : Separated d P) (c : R k d → C k d)

def assign : Index P d → C m d
  | .inl (r,i) => embedC i.val (c r)
  | .inr r => rootCol r.val

def copies : R m d → C m d := (assign c) ∘ (number hp).symm

theorem layout :
    (minor (copies hp c)).submatrix (number hp) (number hp) =
      fromBlocks (blockDiagonal (fun _ : ↥P => minor c)) 0 0 (1 : Matrix (Other P d) _ ℤ) := by
  ext i j
  change A _ d (number hp i) (assign c ((number hp).symm (number hp j))) = _
  rw [Equiv.symm_apply_apply]
  rcases i with ⟨r,i⟩|r <;> rcases j with ⟨s,j⟩|s
  · rw [fromBlocks_apply₁₁,blockDiagonal_apply',inBlock,assign]
    by_cases he : i = j
    · subst j; rw [ite_eq_left rfl,diagonal]; rfl
    rw [ite_eq_right he,cross hp r he]
  · rw [fromBlocks_apply₁₂,assign,root_column]
    exact ite_eq_right (fun h => s.property ⟨(r,i),h⟩)
  · rw [fromBlocks_apply₂₁,outBlock,assign,outside]; rfl
  rw [fromBlocks_apply₂₂,outBlock,assign,root_column,Matrix.one_apply]
  by_cases h : r = s
  · subst s; rw [ite_eq_left rfl,ite_eq_left rfl]
  rw [ite_eq_right (fun e => h (Subtype.ext e)),ite_eq_right h]

theorem power_det :
    (minor (copies hp c)).det = (minor c).det^P.card := by
  rw [← det_submatrix_equiv_self (number hp),layout,det_fromBlocks_zero₂₁,
    det_one,mul_one,det_blockDiagonal,prod_const,card_univ,Fintype.card_coe]

include hp
theorem replicate :
    (maximumOrder d (k+1)) ^ P.card ≤ maximumOrder d (m+1) := by
  obtain ⟨c,hc,he⟩ := maximum_minor (n:=k+1) d
  have h := le_maximum (faces (copies hp c)) d
  rw [torsion_order _ (by rw [power_det]; exact pow_ne_zero _ hc),power_det,
    Int.natAbs_pow,he] at h
  exact h

#print axioms layout
#print axioms power_det
#print axioms replicate
end
end Assembly

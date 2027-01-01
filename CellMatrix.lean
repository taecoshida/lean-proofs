module
public import Pivot
@[expose] public section

namespace OB.CellMatrix
open Pivot
abbrev C := Fin 6
/-- Root pivots and the input p already removed. Read columns in the
order XJ-XH, R-A, R+B, R-L, A+XH-L, XJ-L. Reverse the cdz
orientation if necessary. The row order is A,R,B,L,XH,XJ. -/
def raw : (C → ℤ) →ₗ[ℤ] (C → ℤ) where
  toFun x := ![x 4-x 1, x 1+x 2+x 3, x 2, -x 3-x 4-x 5, x 4-x 0, x 5+x 0]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by funext i; fin_cases i <;> simp <;> ring

def stage (i : C) := 5-i.val

theorem reducible : Eliminable raw stage := by
  apply Eliminable.add (u := 0) (v := 5) (r := -1) (by decide)
  apply Eliminable.add (u := 0) (v := 4) (r := 1) (by decide)
  apply Eliminable.done
  constructor
  · intro i
    fin_cases i <;> norm_num [raw,shear,col,Pi.single_apply]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [stage,raw,shear,col,Pi.single_apply]

/-- A concrete obstruction to permutation-only elimination. Every raw
column has at least two incident rows, so none can be the last pivot. -/
theorem no_single (i : C) : ∃ u v : C, u ≠ v ∧ raw (col i) u ≠ 0 ∧ raw (col i) v ≠ 0 := by
  fin_cases i
  · exact ⟨4,5,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩
  · exact ⟨1,2,by decide,by decide,by decide⟩
  · exact ⟨1,3,by decide,by decide,by decide⟩
  · exact ⟨0,4,by decide,by decide,by decide⟩
  · exact ⟨3,5,by decide,by decide,by decide⟩
end OB.CellMatrix

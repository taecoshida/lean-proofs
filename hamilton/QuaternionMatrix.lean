import QuaternionLift
import FieldClasses
import Mathlib.Algebra.QuaternionBasis
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


def b : F := inc β

theorem b_sq : b^2 = -2 := by rw [b,← map_pow,beta_sq,map_neg,map_ofNat]

def ijk : QuaternionAlgebra.Basis FM (-1:ℚ) 0 (-1) where
  i := !![0,-1;1,0]
  j := !![1,b;b,-1]
  k := !![-b,1;1,b]
  i_mul_i := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [mul_apply,Fin.sum_univ_two]
  i_mul_j := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [mul_apply,Fin.sum_univ_two]
  j_mul_i := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [mul_apply,Fin.sum_univ_two]
  j_mul_j := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mul_apply,Fin.sum_univ_two] <;>
      linear_combination b_sq

def qm : HQ →ₐ[ℚ] FM := ijk.liftHom

theorem formula (q : HQ) :
    qm q = (q.re:F) • (1:FM) + traceZero b q.imI q.imJ q.imK := by
  change algebraMap ℚ FM q.re + q.imI • ijk.i + q.imJ • ijk.j + q.imK • ijk.k = _
  rw [Algebra.algebraMap_eq_smul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ijk,traceZero,Rat.smul_def] <;> ring

theorem norm_det (q : HQ) : (qm q).det = ((Quaternion.normSq q : ℚ):F) := by
  rw [formula,Quaternion.normSq_def',det_fin_two]
  simp [traceZero]
  linear_combination (- (q.imJ:F)^2 - (q.imK:F)^2) * b_sq

theorem adjoint (q : HQ) : qm (star q) = (qm q).adjugate := by
  rw [formula,formula,adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceZero] <;> ring

theorem integer_vec (x : Z) : qm (vec (cv x)) = inc.mapMatrix (pure x) := by
  rw [formula]
  ext i j
  change _ = inc (pure x i j)
  fin_cases i <;> fin_cases j <;> simp [vec,cv,pure,traceZero,b]

#print axioms formula
#print axioms norm_det
#print axioms adjoint
#print axioms integer_vec
end
end KSProbe.BT

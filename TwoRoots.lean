module
public import Torsion
@[expose] public section


/-! Recover the multiplicity of n from the trace of a symmetric
matrix satisfying (B-I)(B-nI)=0. -/
open Matrix Finset
namespace Kalai
variable {I : Type} [Fintype I] [DecidableEq I]
theorem roots {B : Matrix I I ℝ} (h : B.IsHermitian) {n : ℝ}
    (he : B*B = n • B + (B - n • (1:Matrix I I ℝ))) (i : I) :
    h.eigenvalues i = n ∨ h.eigenvalues i = 1 := by
  let v := (h.eigenvectorBasis i).ofLp
  let a := h.eigenvalues i
  have hv : v ≠ 0 := fun hz => h.eigenvectorBasis.orthonormal.ne_zero i ((WithLp.ofLp_eq_zero _).mp hz)
  have ha : B *ᵥ v = a • v := h.mulVec_eigenvectorBasis i
  have hh := congrArg (fun C : Matrix I I ℝ => C *ᵥ v) he
  rw [← mulVec_mulVec,ha,mulVec_smul,ha,add_mulVec,smul_mulVec,ha,sub_mulVec,ha,
    smul_mulVec,one_mulVec] at hh
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  have he' := congrFun hh j
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] at he'
  have hz : (a - n) * (a - 1) * v j = 0 := by linear_combination he'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hj)).imp sub_eq_zero.mp sub_eq_zero.mp

theorem det_of_two_roots {B : Matrix I I ℝ} (h : B.IsHermitian) {n : ℝ} (hn : 1 < n)
    (he : B*B = n • B + (B - n • (1:Matrix I I ℝ))) (b : ℕ)
    (ht : B.trace = Fintype.card I + b*(n-1)) : B.det = n^b := by
  classical
  let U := univ.filter (fun i => h.eigenvalues i = n)
  have hx (i : I) : h.eigenvalues i = 1 + (if h.eigenvalues i = n then n-1 else 0) := by
    rcases roots h he i with he'|he'
    · rw [ite_eq_left he',he']; ring
    rw [ite_eq_right (he' ▸ hn.ne : h.eigenvalues i ≠ n),he',add_zero]
  have htr := h.trace_eq_sum_eigenvalues
  have hd := h.det_eq_prod_eigenvalues
  simp only [RCLike.ofReal_real_eq_id,id_eq] at htr hd
  rw [ht,sum_congr rfl (fun i _ => hx i),sum_add_distrib,← sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,mul_one] at htr
  have hc : U.card = b := by
    exact_mod_cast (mul_right_cancel₀ (sub_ne_zero.mpr hn.ne') (add_left_cancel htr)).symm
  have hp (i : I) : h.eigenvalues i = if h.eigenvalues i = n then n else 1 := by
    split
    · assumption
    · exact (roots h he i).resolve_left (by assumption)
  rw [hd,prod_congr rfl (fun i _ => hp i),prod_ite,prod_const,prod_const,one_pow,mul_one,hc]
end Kalai
#print axioms Kalai.det_of_two_roots

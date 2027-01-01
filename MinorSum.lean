module
public import Torsion
@[expose] public section


/-! A rectangular Cauchy–Binet identity over the integers. We count
ordered samples, including repetitions (their determinants vanish). -/
open Finset Matrix Equiv
namespace Kalai
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

theorem expand (A B : Matrix I J ℤ) :
    (A * Bᵀ).det = ∑ c : I → J, (A.submatrix id c).det * ∏ i, B i (c i) := by
  simp only [det_apply', Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
    prod_univ_sum, mul_sum, Fintype.piFinset_univ, prod_mul_distrib, sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem ordered_squares (A : Matrix I J ℤ) :
    (∑ c : I → J, (A.submatrix id c).det ^ 2) =
      (Fintype.card I).factorial * (A * Aᵀ).det := by
  have he (σ : Perm I) :
      (∑ c : I → J, (A.submatrix id c).det * ∏ i, A (σ i) (c i)) =
      (Perm.sign σ:ℤ) * (A * Aᵀ).det := by
    have hh := expand A (A.submatrix σ id)
    have hm : A * (A.submatrix σ id)ᵀ = (A * Aᵀ).submatrix id σ := by
      ext; simp [Matrix.mul_apply]
    rw [hm,det_permute'] at hh
    exact hh.symm
  calc
    _ = ∑ c : I → J, ∑ σ : Perm I, (Perm.sign σ : ℤ) *
        ((A.submatrix id c).det * ∏ i, A (σ i) (c i)) := by
        apply sum_congr rfl
        intro c _
        rw [pow_two]
        conv_lhs => rhs; rw [det_apply']
        rw [mul_sum]
        apply sum_congr rfl
        intro σ _
        simp only [Int.cast_id,submatrix_apply,id_eq]; ring
    _ = ∑ _ : Perm I, (A * Aᵀ).det := by
        rw [sum_comm]; apply sum_congr rfl
        intro σ _
        rw [← mul_sum, he, ← mul_assoc, ← Units.val_mul,Int.units_mul_self, Units.val_one,one_mul]
    _ = _ := by rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]

theorem large_minor [Nonempty J] (A : Matrix I J ℤ) :
    ∃ c : I → J, (Fintype.card I).factorial * (A * Aᵀ).det ≤
       ((Fintype.card J:ℤ)^Fintype.card I) * (A.submatrix id c).det ^ 2 := by
  classical
  obtain ⟨c,_,hc⟩ := exists_max_image (univ : Finset (I → J))
     (fun u => (A.submatrix id u).det ^ 2) univ_nonempty
  have h := sum_le_sum hc
  rw [ordered_squares,sum_const,card_univ,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow] at h
  exact ⟨c,h⟩
end Kalai
#print axioms Kalai.ordered_squares
#print axioms Kalai.large_minor

module
public import MinorSum
public import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section


/-! Count the contribution of all orderings of a single minor.
For the reverse bound count only injective samples. -/
open Finset Matrix Equiv
namespace Kalai
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

omit [Fintype J] in
theorem inj_minor {A : Matrix I J ℤ} {c : I → J} (h : (A.submatrix id c).det ≠ 0) :
    Function.Injective c := by
  intro i j e
  by_contra hij
  exact h (det_zero_of_column_eq hij (fun k => by simp [e]))

theorem one_minor (A : Matrix I J ℤ) (c : I → J) (h : (A.submatrix id c).det ≠ 0) :
    (A.submatrix id c).det ^ 2 ≤ (A * Aᵀ).det := by
  classical
  let u := fun σ : Perm I => c ∘ σ
  let f := fun t => (A.submatrix id t).det ^ 2
  have hi : Function.Injective u := by
    intro σ τ he
    exact Equiv.ext (fun i => inj_minor h (congrFun he i))
  have hf : ∀ σ, f (u σ) = f c := by
    intro σ
    change ((A.submatrix id c).submatrix id σ).det ^ 2 = _
    rw [det_permute',mul_pow,pow_two,Int.cast_id,← Units.val_mul,Int.units_mul_self,Units.val_one,
      one_mul]
  have hh : ∑ s ∈ univ.image u, f s ≤ ∑ s, f s :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [sum_image hi.injOn] at hh
  simp_rw [hf] at hh
  rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul] at hh
  unfold f at hh
  rw [ordered_squares] at hh
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℤ) < (Fintype.card I).factorial)).mp hh

theorem sharp_average (A : Matrix I J ℤ) (z : ℤ)
    (hz : ∀ c : I → J, (A.submatrix id c).det ^ 2 ≤ z) :
    (A * Aᵀ).det ≤ ((Fintype.card J).choose (Fintype.card I):ℤ) * z := by
  classical
  let f := fun c => (A.submatrix id c).det ^ 2
  have he : ∑ c : I ↪ J, f c = ∑ c, f c := by
    refine Fintype.sum_of_injective (fun x : I ↪ J => (x : I → J))
      (fun x y h => Function.Embedding.ext (congrFun h)) _ _ ?_ (fun _ => rfl)
    intro c hn
    by_contra hc
    exact hn ⟨⟨c,inj_minor (A:=A) (by intro h; exact hc (by simp [f,h]))⟩,rfl⟩
  have hh : ∑ c : I ↪ J, f c ≤ ∑ _ : I ↪ J, z := sum_le_sum (fun c _ => hz c)
  rw [he,sum_const,card_univ,Fintype.card_embedding_eq,Nat.descFactorial_eq_factorial_mul_choose,
    nsmul_eq_mul,Nat.cast_mul,mul_assoc] at hh
  unfold f at hh
  rw [ordered_squares] at hh
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℤ) < (Fintype.card I).factorial)).mp hh
end Kalai
#print axioms Kalai.one_minor
#print axioms Kalai.sharp_average

import Intertwine
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


theorem anticomm (v x : Z) :
    pure v * pure x + pure x * pure v = (-2*((v ⬝ᵥ x : ℤ):R)) • (1:Mat) := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pure,traceZero,dotProduct,Fin.sum_univ_three] <;>
    first | ring1 | linear_combination ((2:R)*((v 1:R)*(x 1:R)+ (v 2:R)*(x 2:R)))*beta_sq

theorem square (v : Z) : pure v * pure v = (-((v ⬝ᵥ v : ℤ):R)) • (1:Mat) := by
  apply smul_right_injective Mat (two_ne_zero (α:=R))
  dsimp only
  rw [two_smul R,anticomm,smul_smul,neg_mul,mul_neg]

theorem pure_sub (v x : Z) : pure (v-x) = pure v - pure x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pure,traceZero] <;> ring

theorem cast_dot (v x : Z) : ((v ⬝ᵥ x:ℤ):ℚ) = cv v ⬝ᵥ cv x := by
  simp [dotProduct,cv]

theorem scaled_turn (v x y : Z) (hv : cv v ≠ 0) (t : ℤ)
    (he : (t:ℚ) • (rotM (cv v) *ᵥ cv x) = cv y) :
    (v ⬝ᵥ v) • y = (2*t*(v ⬝ᵥ x)) • v - (t*(v ⬝ᵥ v)) • x := by
  have hn := dot_self_ne_zero hv
  rw [rotM,sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec] at he
  funext i
  apply Int.cast_injective (α:=ℚ)
  have hh := congrFun he i
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,op_smul_eq_mul] at hh
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,
    cast_dot]
  change _ * cv y i = _ * cv v i - _ * cv x i
  rw [← hh]
  field_simp

theorem rotation (v : Z) (hv : cv v ≠ 0) : Lift (rot (cv v) hv) (pure v) := by
  have hn : (v ⬝ᵥ v:ℤ) ≠ 0 := by
    have h := dot_self_ne_zero hv
    rw [← cast_dot] at h
    exact_mod_cast h
  have hn' : ((v ⬝ᵥ v:ℤ):R) ≠ 0 := by exact_mod_cast hn
  refine ⟨by rw [pure_det];exact hn', fun x y t he => ?_⟩
  have hy := congrArg pure (scaled_turn v x y hv t he)
  rw [pure_mul,pure_sub,pure_mul,pure_mul] at hy
  apply smul_right_injective Mat hn'
  dsimp only
  rw [← smul_mul_assoc _ (pure y),hy,sub_mul,smul_mul_assoc,square,smul_mul_assoc]
  have hh := anticomm v x
  rw [eq_sub_iff_add_eq.mpr hh]
  apply Matrix.ext; intro i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Int.cast_mul,
    Int.cast_ofNat]
  ring

#print axioms rotation
end
end KSProbe.BT

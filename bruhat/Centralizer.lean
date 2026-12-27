import Intertwine
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


variable {A B C : Mat}

theorem central {A : Mat} (h : Lift 1 A) : ∃ z : R, z ≠ 0 ∧ A = z • (1:Mat) := by
  have hc (v : Z) : A * pure v = pure v * A := by
    have hv : ((1:ℤ):ℚ) • ((1:M3) *ᵥ cv v) = cv v := by simp
    simpa using h.2 v v 1 hv
  have he (v : Z) (i j : Fin 2) : A i 0 * pure v 0 j + A i 1 * pure v 1 j =
      pure v i 0 * A 0 j + pure v i 1 * A 1 j := by
    have h' : (A * pure v) i j = (pure v * A) i j := congrArg (fun M : Mat => M i j) (hc v)
    rwa [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two] at h'
  have h₁ := he ![1,0,0] 0 0
  have h₂ := he ![1,0,0] 0 1
  have h₃ := he ![0,1,0] 0 1
  simp [pure,traceZero] at h₁ h₂ h₃
  have hz : A 0 1 = 0 := by
    apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
    rw [mul_zero]
    linear_combination -h₃ + β * h₂
  have hd : A 1 0 = 0 := by rw [hz] at h₁; simpa using h₁.symm
  have hh : A = A 0 0 • (1:Mat) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hz,hd,h₂]
  refine ⟨_,fun h0 => h.1 ?_,hh⟩
  rw [hh,h0,zero_smul,det_zero]

theorem cancel (h : A.det ≠ 0) (he : A * B = A * C) : B = C := by
  have hh := congrArg (A.adjugate * ·) he
  rw [← mul_assoc,← mul_assoc,adjugate_mul,smul_mul_assoc,smul_mul_assoc,one_mul,one_mul] at hh
  exact smul_right_injective Mat h hh

theorem unscale {g : SO3} {u : R} (hu : u ≠ 0) (h : Lift g (u • A)) : Lift g A := by
  refine ⟨fun he => h.1 (by rw [det_smul,he,mul_zero]),fun x y t ht => ?_⟩
  have hh := h.2 x y t ht
  rw [smul_mul_assoc,smul_comm (t:R) u,mul_smul_comm] at hh
  exact smul_right_injective Mat hu hh

theorem scale {g : SO3} {u : R} (hu : u ≠ 0) (h : Lift g A) : Lift g (u • A) := by
  refine ⟨by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ hu) h.1,fun x y t ht => ?_⟩
  rw [smul_mul_assoc,smul_comm (t:R) u,h.2 x y t ht,mul_smul_comm]

#print axioms central
end
end KSProbe.BT

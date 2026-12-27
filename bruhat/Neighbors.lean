import IntegralLifts
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


variable {A : Mat}

theorem first_factor (h : ¬IsUnit A.det) : ∃ i B, A = D i * B := by
  obtain ⟨i,B,he⟩ := divisible A h
  refine ⟨i,-B,?_⟩
  apply smul_right_injective Mat (show (-3:R) ≠ 0 by norm_num)
  dsimp only
  rw [← one_mul A,← smul_mul_assoc,← D_sq i,mul_assoc,he,
    mul_smul_comm,mul_neg,neg_smul,smul_neg,neg_neg]

theorem full_D (i : Fin 4) : (D i).det ≠ 0 := by rw [D_det];norm_num

theorem lowers (i : Fin 4) (B : Mat) (h : B.det ≠ 0) :
    (D i * B).det.valuation = B.det.valuation + 1 := by
  rw [det_mul,D_det,PadicInt.valuation_mul (by norm_num) h]
  have hn : (3:R).valuation = 1 := by simpa using (PadicInt.valuation_p (p:=3))
  rw [hn,add_comm]

theorem generate (A : Mat) (h : A.det ≠ 0) :
    ∃ (g : Gam) (B U : Mat), Lift g B ∧ IsUnit U.det ∧ A = B * U := by
  induction A using WellFounded.induction (measure (fun M : Mat => M.det.valuation)).wf with
  | h A ih =>
    by_cases hu : IsUnit A.det
    · exact ⟨1,1,A,unit_lift,hu,(one_mul _).symm⟩
    obtain ⟨i,B,rfl⟩ := first_factor hu
    have hb : B.det ≠ 0 := fun hz => h (by rw [det_mul,hz,mul_zero])
    obtain ⟨g,C,U,hc,hu',he⟩ := ih B (show B.det.valuation < (D i * B).det.valuation by
      rw [lowers i B hb];omega) hb
    exact ⟨_,_,U,times (D_lift i) hc,hu',by rw [he,mul_assoc]⟩

#print axioms first_factor
#print axioms generate
end
end KSProbe.BT

import PHYSICS_NOGO_C01_LEAN_R1_STATEMENT
/-! The projection form of the coloring theorem. A direct trace argument
identifies the determinant of a reflection in dimension three. -/
open Matrix
namespace KSProbe.Proj
abbrev M := Matrix (Fin 3) (Fin 3) ℚ
structure Good (P : M) : Prop where
  symm : Pᵀ = P
  idem : P * P = P
  entries : ∀ i j, P i j ∈ Z6

variable {P Q : M}
theorem good_one : Good 1 := by
  refine ⟨transpose_one,one_mul _,fun i j => ?_⟩
  rw [Matrix.one_apply]
  split <;> simp

theorem good_zero : Good 0 := ⟨transpose_zero,zero_mul _,fun _ _ => Z6.zero_mem⟩

theorem Good.flip (p : Good P) : Good (1-P) := by
  refine ⟨by rw [transpose_sub,transpose_one,p.symm],?_,fun i j =>
    Z6.sub_mem (good_one.entries i j) (p.entries i j)⟩
  rw [sub_mul,one_mul,mul_sub,mul_one,p.idem,sub_self,sub_zero]

theorem Good.reverse (p : Good P) (q : Good Q) (h : P * Q = 0) : Q * P = 0 := by
  simpa only [transpose_mul,p.symm,q.symm,transpose_zero] using congrArg Matrix.transpose h

theorem Good.join (p : Good P) (q : Good Q) (h : P * Q = 0) : Good (P+Q) := by
  refine ⟨by rw [transpose_add,p.symm,q.symm],?_,fun i j =>
    Z6.add_mem (p.entries i j) (q.entries i j)⟩
  rw [add_mul,mul_add,mul_add,p.idem,h,p.reverse q h,q.idem,zero_add,add_zero]

def R (P : M) := P+P-1

theorem squared (p : Good P) : R P * R P = 1 := by
  unfold R
  simp only [sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,p.idem]
  abel

theorem singular {A B : M} (e : A * B = 0) (hb : B ≠ 0) : A.det = 0 := by
  by_contra hn
  apply hb
  calc
    B = A⁻¹ * A * B := by rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),one_mul]
    _ = 0 := by rw [mul_assoc,e,mul_zero]

theorem cubic (A : M) :
    (1+A).det - (1-A).det = 2*(A.trace+A.det) := by
  simp only [det_fin_three,trace_fin_three,Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply]
  norm_num
  ring

theorem tr_one : (1 : M).trace = 3 := by norm_num [trace_one]

theorem signs (p : Good P) (h0 : P ≠ 0) (h1 : P ≠ 1) :
    (P.trace = 1 ∧ (R P).det = 1) ∨ (P.trace = 2 ∧ (R P).det = -1) := by
  have hA : (1+R P).det = 0 := by
    refine singular (B:=1-P) ?_ (sub_ne_zero.mpr (Ne.symm h1))
    unfold R
    simp only [add_mul,sub_mul,mul_sub,mul_one,one_mul,p.idem]
    abel
  have hB : (1-R P).det = 0 := by
    refine singular (B:=P) ?_ h0
    unfold R
    simp only [sub_mul,add_mul,one_mul,p.idem]
    abel
  have ht := cubic (R P)
  rw [hA,hB,show (R P).trace = P.trace+P.trace-3 by
    rw [R,trace_sub,trace_add,tr_one]] at ht
  have hd := congrArg Matrix.det (squared p)
  rw [det_mul,det_one] at hd
  rcases mul_eq_zero.mp (show ((R P).det - 1)*((R P).det + 1) = 0 by nlinarith) with h|h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem trace_cases (p : Good P) : P = 0 ∨ P = 1 ∨ P.trace = 1 ∨ P.trace = 2 := by
  by_cases a : P = 0
  · exact Or.inl a
  by_cases b : P = 1
  · exact Or.inr (Or.inl b)
  exact Or.inr (Or.inr ((signs p a b).imp And.left And.left))

theorem det_unit (p : Good P) (h : P.trace = 1) : (R P).det = 1 := by
  have a : P ≠ 0 := by intro e; rw [e,trace_zero] at h; norm_num at h
  have b : P ≠ 1 := by intro e; rw [e,tr_one] at h; norm_num at h
  exact ((signs p a b).resolve_right (by rintro ⟨k,_⟩; linarith)).2
end KSProbe.Proj
#print axioms KSProbe.Proj.signs

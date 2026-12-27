import QuaternionMatrix
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


abbrev Coeff := Fin 4 → R

def combine : Coeff →ₗ[R] Mat where
  toFun x := x 0 • (1:Mat) + traceZero β (x 1) (x 2) (x 3)
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [traceZero] <;> ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [traceZero] <;> ring

def dual (A : Mat) : Coeff :=
  ![A 0 0 + A 1 1,A 1 0 - A 0 1,
    -(A 0 0 - A 1 1) - β * (A 1 0 + A 0 1),β * (A 0 0 - A 1 1) - (A 1 0 + A 0 1)]

theorem dual_combine (x : Coeff) : dual (combine x) = (2:R) • x := by
  funext i
  fin_cases i <;> simp [dual,combine,traceZero]
  · ring
  · ring
  · linear_combination (-2*x 2) * beta_sq
  · linear_combination (-2*x 3) * beta_sq

theorem combine_dual (A : Mat) : combine (dual A) = (2:R) • A := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [dual,combine,traceZero]
  · linear_combination (A 1 1 - A 0 0) * beta_sq
  · linear_combination (-(A 1 0 + A 0 1)) * beta_sq
  · linear_combination (-(A 1 0 + A 0 1)) * beta_sq
  · linear_combination (A 0 0 - A 1 1) * beta_sq

theorem quaternion_basis : Function.Bijective combine := by
  constructor
  · intro x y h
    apply smul_right_injective Coeff (two_ne_zero (α:=R))
    exact (dual_combine x).symm.trans ((congrArg dual h).trans (dual_combine y))
  intro A
  have h : IsUnit (2:R) := by rw [unit_iff,map_ofNat]; decide
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv'.mp h
  exact ⟨s • dual A,by rw [map_smul,combine_dual,smul_smul,hs,one_smul]⟩

theorem trace_criterion (x : Coeff) : (combine x).trace = 0 ↔ x 0 = 0 := by
  have ht : (combine x).trace = 2 * x 0 := by
    simp [combine,traceZero,Matrix.trace,Fin.sum_univ_two]
    ring
  rw [ht,mul_eq_zero,or_iff_right (two_ne_zero (α:=R))]

theorem pure_basis (A : Mat) : A.trace = 0 ↔
    ∃! x : Fin 3 → R, A = traceZero β (x 0) (x 1) (x 2) := by
  obtain ⟨u,rfl⟩ := quaternion_basis.2 A
  rw [trace_criterion]
  have hh (x : Fin 3 → R) : traceZero β (x 0) (x 1) (x 2) =
      combine ![0,x 0,x 1,x 2] := by simp [combine]
  constructor
  · intro hu
    refine ⟨![u 1,u 2,u 3],by simp [combine,hu],?_⟩
    intro y hy
    rw [hh] at hy
    have he := quaternion_basis.1 hy
    funext i
    fin_cases i <;> simp [he]
  rintro ⟨x,hx,_⟩
  rw [hh] at hx
  rw [quaternion_basis.1 hx]
  rfl

theorem isotropic : ∃ x : Fin 3 → F, x ≠ 0 ∧ x ⬝ᵥ x = 0 := by
  refine ⟨![1,1,b],fun h => one_ne_zero (α:=F) (congrFun h 0),?_⟩
  simp [dotProduct,Fin.sum_univ_three]
  linear_combination b_sq

#print axioms quaternion_basis
#print axioms pure_basis
#print axioms isotropic
end
end KSProbe.BT

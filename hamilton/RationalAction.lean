import QuaternionMatrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


abbrev G2 := GeneralLinearGroup (Fin 2) F
abbrev PG := ProjGenLinGroup (Fin 2) F
abbrev pg : G2 →* PG := ProjGenLinGroup.mk

theorem det_ne {q : HQ} (h : q ≠ 0) : (qm q).det ≠ 0 := by
  rw [norm_det]
  exact_mod_cast Quaternion.normSq_ne_zero.mpr h

def groupMatrix (q : HQ) (h : q ≠ 0) : G2 :=
  GeneralLinearGroup.mkOfDetNeZero (qm q) (det_ne h)

theorem pg_equal {A B : G2} : pg A = pg B ↔
    ∃ c : F, c ≠ 0 ∧ (B.val : FM) = c • (A.val : FM) := by
  rw [pg,ProjGenLinGroup.mk_eq_mk_iff]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u,u.ne_zero,by rw [GeneralLinearGroup.coe_mul,GeneralLinearGroup.coe_scalar,
      scalar_apply,← smul_eq_mul_diagonal]⟩
  rintro ⟨c,hc,he⟩
  refine ⟨Units.mk0 c hc,Units.ext ?_⟩
  rw [GeneralLinearGroup.coe_mul,GeneralLinearGroup.coe_scalar,scalar_apply,
    ← smul_eq_mul_diagonal]
  exact he.symm

def projective (g : SO3) : PG :=
  pg (groupMatrix (lift_exists g).choose (lift_exists g).choose_spec.1)

theorem pg_lift {g : SO3} {q : HQ} (h : lifts g q) :
    projective g = pg (groupMatrix q h.1) := by
  let r := (lift_exists g).choose
  have hr : lifts g r := (lift_exists g).choose_spec
  obtain ⟨a,ha,he⟩ := lift_unique h hr
  change pg (groupMatrix r hr.1) = _
  rw [pg_equal]
  refine ⟨a,by exact_mod_cast ha,?_⟩
  change qm q = (a:F) • qm r
  rw [he,map_smul]
  ext i j
  simp [Rat.smul_def]

def rho : SO3 →* PG where
  toFun := projective
  map_one' := by
    have h : lifts 1 1 := ⟨one_ne_zero,fun x => by
      change 1 * vec x = vec ((1:M3) *ᵥ x) * 1
      rw [one_mulVec,one_mul,mul_one]⟩
    rw [pg_lift h,show groupMatrix 1 h.1 = 1 from Units.ext (map_one qm),map_one]
  map_mul' g h := by
    obtain ⟨q,hq⟩ := lift_exists g
    obtain ⟨r,hr⟩ := lift_exists h
    rw [pg_lift (product hq hr),pg_lift hq,pg_lift hr,← map_mul]
    exact congrArg pg (Units.ext (map_mul qm q r))

#print axioms pg_equal
#print axioms pg_lift
#print axioms rho
end
end KSProbe.BT

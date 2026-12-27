import RationalAction
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


theorem vec_scale (t : ℚ) (x : V3) : vec (t • x) = t • vec x := by
  apply QuaternionAlgebra.ext <;> simp [vec]

theorem lift_equation {g : SO3} {q : HQ} (h : lifts g q) (x y : Z) (t : ℤ)
    (he : (t:ℚ) • (g.val *ᵥ cv x) = cv y) :
    (t:F) • (qm q * inc.mapMatrix (pure x)) = inc.mapMatrix (pure y) * qm q := by
  have ht := congrArg qm (congrArg ((t:ℚ) • ·) (h.2 (cv x)))
  rw [← smul_mul_assoc (t:ℚ) (vec (g.val *ᵥ cv x)),← vec_scale,he,map_smul,
    map_mul,map_mul,integer_vec,integer_vec] at ht
  refine Eq.trans ?_ ht
  ext i j
  simp [Rat.smul_def]

theorem push_scalar (s : R) (A : Mat) :
    inc.mapMatrix (s • A) = inc s • inc.mapMatrix A := by
  ext i j
  change inc (s * A i j) = inc s * inc (A i j)
  rw [map_mul]

theorem integral_lift {g : SO3} {q : HQ} (h : lifts g q) {A : Mat}
    (ha : A.det ≠ 0) {s : F} (he : inc.mapMatrix A = s • qm q) : Lift g A := by
  refine ⟨ha,fun x y t ht => ?_⟩
  have hi : Function.Injective (inc.mapMatrix : Mat → FM) := by
    intro B C e
    exact Matrix.ext fun i j => inc_inj (congrArg (fun M : FM => M i j) e)
  apply hi
  rw [push_scalar,map_mul,map_mul,he,map_intCast,smul_mul_assoc,smul_comm (t:F),
    lift_equation h x y t ht,mul_smul_comm]

def fromR (A : Mat) (ha : A.det ≠ 0) : G2 :=
  GeneralLinearGroup.mkOfDetNeZero (inc.mapMatrix A) (by rw [← RingHom.map_det]; exact inc_ne ha)

theorem pgl_clear (g : SO3) :
    ∃ (A : Mat) (h : Lift g A), rho g = pg (fromR A h.1) := by
  obtain ⟨q,hq⟩ := lift_exists g
  obtain ⟨s,A,hs,ha,he⟩ := integral_rep _ (det_ne hq.1)
  refine ⟨A,integral_lift hq ha he,?_⟩
  change projective g = _
  rw [pg_lift hq,pg_equal]
  exact ⟨inc s,inc_ne hs,he⟩

#print axioms integral_lift
#print axioms pgl_clear
end
end KSProbe.BT

import ThreeAdic
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


def cv (x : Z) : Fin 3 → ℚ := fun i => x i

theorem cv_mul (t : ℤ) (x : Z) : cv (t • x) = (t:ℚ) • cv x := by
  ext i; simp [cv]

theorem clear (g : Gam) (x : Z) :
    ∃ s : ℤ, s ≠ 0 ∧ ∃ z : Z, (s:ℚ) • ((g:SO3).val *ᵥ cv x) = cv z := by
  obtain ⟨k,hk⟩ := exists_intAt g.property
  choose a ha using hk
  refine ⟨3^k,by positivity,Matrix.of a *ᵥ x,?_⟩
  ext i
  simp only [cv,mulVec,dotProduct,of_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,
    Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Finset.mul_sum,← ha]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem pure_mul (t : ℤ) (x : Z) : pure (t • x) = (t:R) • pure x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pure,traceZero] <;> ring

/-- Integral representatives of a projective lift. The equation
intertwines conjugation after clearing any common denominator. -/
def Lift (g : SO3) (A : Mat) :=
  A.det ≠ 0 ∧ ∀ (x y : Z) (t : ℤ), (t:ℚ) • (g.val *ᵥ cv x) = cv y →
    (t:R) • (A * pure x) = pure y * A

theorem unit_lift : Lift 1 1 := by
  refine ⟨by simp,fun x y t ht => ?_⟩
  change (t:ℚ) • ((1:M3) *ᵥ cv x) = _ at ht
  rw [one_mulVec,← cv_mul] at ht
  have h : t • x = y := funext fun i => Int.cast_injective (α:=ℚ) (congrFun ht i)
  rw [one_mul,mul_one,h.symm,pure_mul]

theorem compose {g : SO3} {h : Gam} {A B : Mat} (ha : Lift g A) (hb : Lift h B) :
    Lift (g * h) (A * B) := by
  refine ⟨by rw [det_mul]; exact mul_ne_zero ha.1 hb.1,fun x y t ht => ?_⟩
  obtain ⟨s,hs,z,hz⟩ := clear h x
  have hzy : (t:ℚ) • (g.val *ᵥ cv z) = cv (s • y) := by
    change (t:ℚ) • ((g.val * (h:SO3).val) *ᵥ cv x) = cv y at ht
    rw [← hz,mulVec_smul,smul_comm, mulVec_mulVec,ht,cv_mul]
  have hg := ha.2 _ _ _ hzy
  rw [pure_mul,smul_mul_assoc] at hg
  apply smul_right_injective Mat (show (s:R) ≠ 0 by exact_mod_cast hs)
  dsimp only
  rw [smul_comm (s:R) (t:R),mul_assoc,← mul_smul_comm, hb.2 _ _ _ hz,← mul_assoc,
    ← smul_mul_assoc,hg,smul_mul_assoc,mul_assoc]

theorem times {g h : Gam} {A B : Mat} (ha : Lift g A) (hb : Lift h B) :
    Lift (↑(g*h) : SO3) (A * B) := compose ha hb

#print axioms compose
end
end KSProbe.BT

import TwoTurns
import Mathlib.Algebra.Quaternion
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


open scoped Quaternion
abbrev HQ := ℍ[ℚ]
def vec (x : V3) : HQ := ⟨0,x 0,x 1,x 2⟩

theorem vec_inj : Function.Injective vec := by
  intro x y h
  funext i
  fin_cases i
  · exact congrArg QuaternionAlgebra.imI h
  · exact congrArg QuaternionAlgebra.imJ h
  · exact congrArg QuaternionAlgebra.imK h

def lifts (g : SO3) (q : HQ) : Prop :=
  q ≠ 0 ∧ ∀ x : V3, q * vec x = vec (g.val *ᵥ x) * q

theorem conjugation {g : SO3} {q : HQ} (h : lifts g q) (x : V3) :
    q * vec x * q⁻¹ = vec (g.val *ᵥ x) := by
  rw [h.2,mul_assoc,mul_inv_cancel₀ h.1,mul_one]

theorem half_turn (v : V3) (h : v ≠ 0) : lifts (rot v h) (vec v) := by
  refine ⟨fun e => h (vec_inj (e.trans (show (0:HQ) = vec 0 from rfl))),fun x => ?_⟩
  change vec v * vec x = vec (rotM v *ᵥ x) * vec v
  rw [rotM,sub_mulVec,smul_mulVec,vecMulVec_mulVec,one_mulVec]
  have hn : 2 / (v ⬝ᵥ v) * (v ⬝ᵥ v) = 2 := div_mul_cancel₀ _ (dot_self_ne_zero h)
  rw [dotProduct,Fin.sum_univ_three] at hn

  simp only [dotProduct, Fin.sum_univ_three]
  generalize 2 / (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) = d at hn ⊢
  apply QuaternionAlgebra.ext <;>
    simp [vec] <;>
    first | ring1 | linear_combination (v 0*x 0+v 1*x 1+v 2*x 2) * hn

theorem product {g h : SO3} {q r : HQ} (hq : lifts g q) (hr : lifts h r) :
    lifts (g*h) (q*r) := by
  refine ⟨mul_ne_zero hq.1 hr.1,fun x => ?_⟩
  change _ = vec ((g.val * h.val) *ᵥ x) * _
  rw [mul_assoc,hr.2,← mul_assoc,hq.2,mulVec_mulVec,mul_assoc]

theorem lift_exists (g : SO3) : ∃ q : HQ, lifts g q := by
  obtain ⟨u,v,hu,hv,rfl⟩ := two_turns g
  exact ⟨_,product (half_turn u hu) (half_turn v hv)⟩

theorem commutes_vec (q : HQ) (h : ∀ x, q * vec x = vec x * q) :
    q = (q.re : HQ) := by
  have e₁ := congrArg QuaternionAlgebra.imI (h ![0,1,0])
  have e₂ := congrArg QuaternionAlgebra.imJ (h ![1,0,0])
  have e₃ := congrArg QuaternionAlgebra.imK (h ![1,0,0])
  have e₄ := congrArg QuaternionAlgebra.imK (h ![0,1,0])
  simp [vec] at e₁ e₂ e₃ e₄
  apply QuaternionAlgebra.ext <;> simp <;> linarith

theorem lift_unique {g : SO3} {q r : HQ} (hq : lifts g q) (hr : lifts g r) :
    ∃ a : ℚ, a ≠ 0 ∧ q = a • r := by
  have hs (x : V3) : r⁻¹ * q * vec x = vec x * (r⁻¹ * q) := by
    apply mul_left_cancel₀ hr.1
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ hr.1,one_mul,hq.2,
      ← mul_assoc,hr.2,mul_assoc,mul_inv_cancel_left₀ hr.1]
  have he := commutes_vec _ hs
  have hz : q = (r⁻¹ * q).re • r := by
    have hc := congrArg (r * ·) he
    rw [mul_inv_cancel_left₀ hr.1] at hc
    exact hc.trans (Quaternion.mul_coe_eq_smul _ _)
  exact ⟨_,fun hh => hq.1 (by rw [hz,hh,zero_smul]),hz⟩

#print axioms half_turn
#print axioms lift_exists
#print axioms lift_unique
end
end KSProbe.BT

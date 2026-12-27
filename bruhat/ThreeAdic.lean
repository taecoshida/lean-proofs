import CosetDistance
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


abbrev R := ℤ_[3]
abbrev M (S : Type) := Matrix (Fin 2) (Fin 2) S
abbrev Mat := M R
abbrev Z := Fin 3 → ℤ

def red : R →+* ZMod 3 := PadicInt.toZMod
theorem red_zero (x : R) : red x = 0 ↔ (3:R) ∣ x := by
  change PadicInt.toZMod x = (0:ZMod 3) ↔ _
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
  norm_num

theorem unit_iff (x : R) : IsUnit x ↔ red x ≠ 0 := by
  rw [ne_eq,red_zero,PadicInt.isUnit_iff]
  have h := PadicInt.norm_lt_one_iff_dvd x
  norm_num at h
  rw [← h,not_lt]
  exact ⟨fun h => h.ge,fun h => le_antisymm (PadicInt.norm_le_one _) h⟩

theorem red_three : red 3 = 0 := (red_zero _).mpr dvd_rfl

open Polynomial in
theorem root : ∃ b : R, b^2 = -2 ∧ red b = 1 := by
  let F : ℤ[X] := X^2 + C 2
  have h : ‖(2:R)‖ = 1 := by
    rw [← PadicInt.isUnit_iff,unit_iff,map_ofNat];decide
  have hd : aeval (1:R) F.derivative = 2 := by simp [F,map_ofNat]
  have he (z : R) : aeval z F = z^2+2 := by simp [F,map_ofNat]
  obtain ⟨b,hb,hb',_⟩ := hensels_lemma (F:=F) (a:=(1:R)) (by
    rw [hd,he,h,one_pow,one_pow,show (1:R)+2 = 3 by norm_num]
    simpa using (PadicInt.norm_lt_one_iff_dvd (3:R)).mpr (by norm_num))
  rw [he] at hb
  rw [hd,h] at hb'
  refine ⟨b,eq_neg_of_add_eq_zero_left hb,?_⟩
  have hm := (PadicInt.norm_lt_one_iff_dvd _).mp hb'
  norm_num at hm
  have hc := (red_zero _).mpr hm
  rwa [map_sub,map_one,sub_eq_zero] at hc

def β : R := root.choose
theorem beta_sq : β^2 = -2 := root.choose_spec.1
theorem beta_mod : red β = 1 := root.choose_spec.2

def traceZero {S : Type} [CommRing S] (b x y z : S) : M S :=
  !![y-b*z, -x+b*y+z; x+b*y+z, -y+b*z]

def pure (v : Z) := traceZero β (v 0) (v 1) (v 2)

theorem pure_det (v : Z) : (pure v).det = ((v ⬝ᵥ v : ℤ):R) := by
  simp only [pure,traceZero,det_fin_two,Fin.sum_univ_succ,dotProduct]
  norm_num
  linear_combination (-(v 1:R)^2-(v 2:R)^2)*beta_sq

#print axioms root
#print axioms pure_det
end
end KSProbe.BT

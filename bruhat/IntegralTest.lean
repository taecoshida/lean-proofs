import Intertwine
import ModThree
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


theorem pure_red (v : Z) : red.mapMatrix (pure v) =
    traceZero 1 (v 0 : ZMod 3) (v 1 : ZMod 3) (v 2 : ZMod 3) := by
  ext u w
  change red (pure v u w) = _
  fin_cases u <;> fin_cases w <;> simp [pure,traceZero,beta_mod]

theorem recover {v : Z} (h : red.mapMatrix (pure v) = 0) (i : Fin 3) : (3:ℤ) ∣ v i := by
  have key : ∀ a b c : ZMod 3, traceZero 1 a b c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by decide +kernel
  rw [pure_red] at h
  obtain ⟨ha,hb,hc⟩ := key _ _ _ h
  rw [cast3]
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem divisibility {v : Z} {A : Mat} {k : ℕ} (hu : IsUnit A.det)
    (B : Mat) (h : (3:R)^(k+1) • B = pure v * A) (i : Fin 3) : (3:ℤ) ∣ v i := by
  apply recover
  have he : red.mapMatrix (pure v * A) = 0 := by
    rw [← h]
    ext u w
    change red _ = 0
    rw [Matrix.smul_apply,smul_eq_mul,map_mul,map_pow,red_three,zero_pow (by omega),zero_mul]
  rw [map_mul] at he
  have h' := congrArg (fun M : M (ZMod 3) => M * (red.mapMatrix A).adjugate) he
  rw [mul_assoc,mul_adjugate,mul_smul_comm,mul_one,zero_mul,← RingHom.map_det] at h'
  exact (smul_eq_zero.mp h').resolve_left ((unit_iff _).mp hu)

theorem unit_integral {g : Gam} {A : Mat} (ha : Lift g A) (hu : IsUnit A.det) :
    (g:SO3) ∈ Octa := by
  rw [← ht_eq_zero_iff]
  cases he : ht g with
  | zero => rfl
  | succ k =>
    have hin := (ht_le_iff g _).mp he.le
    choose a hy using hin
    suffices h : IntAt k g from by have := (ht_le_iff g k).mpr h;omega
    intro i j
    let y := fun u => a u j
    let x : Z := Pi.single j 1
    have hx : cv x = Pi.single j 1 := by ext u; simp [cv,x,Pi.single_apply,apply_ite]
    have h : ((3^(k+1):ℤ):ℚ) • ((g:SO3).val *ᵥ cv x) = cv y := by
      rw [hx,mulVec_single_one]
      funext u
      simp [Matrix.col,cv,y,← hy,mul_comm]
    have hh := ha.2 x y _ h
    rw [Int.cast_pow,Int.cast_ofNat] at hh
    obtain ⟨m,hm⟩ := divisibility hu _ hh i
    have hh' := hy i j
    change a i j = 3*m at hm
    rw [hm,pow_succ,Int.cast_mul,Int.cast_ofNat] at hh'
    exact ⟨m,by linarith⟩

#print axioms unit_integral
end
end KSProbe.BT

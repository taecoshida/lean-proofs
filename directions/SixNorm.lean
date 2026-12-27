import PrimitiveVector
/-! Recognition of all integers with norm supported on 2 and 3. -/
open Matrix
namespace KSProbe.Axes

def regular (v : IV) : Prop := ∃ a b : ℕ, v ⬝ᵥ v = 2^a * 3^b

theorem rational_dot (u v : IV) :
    rational u ⬝ᵥ rational v = ((u ⬝ᵥ v : ℤ) : ℚ) := by
  simp [rational,dotProduct]

theorem norm_nonneg (v : IV) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem support {v : IV} : regular v ↔ ∃ n : ℕ, (v ⬝ᵥ v) ∣ (6:ℤ)^n := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨a+b,3^a*2^b,?_⟩
    rw [h,show (6:ℤ) = 2*3 by decide,mul_pow,pow_add,pow_add]
    ring
  rintro ⟨n,h⟩
  have hn : (v ⬝ᵥ v).natAbs ∣ (2:ℕ)^n*3^n := by
    rw [← mul_pow]
    simpa using Int.natAbs_dvd_natAbs.mpr h
  obtain ⟨s,t,hs,ht,hst⟩ := Nat.dvd_mul.mp hn
  obtain ⟨a,_,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hs
  obtain ⟨b,_,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp ht
  refine ⟨a,b,?_⟩
  have he := congrArg (Nat.cast : ℕ → ℤ) hst
  rw [Int.natAbs_of_nonneg (norm_nonneg v)] at he
  exact_mod_cast he.symm

theorem regular_nonzero {v : IV} (h : regular v) : rational v ≠ 0 := by
  obtain ⟨a,b,h⟩ := h
  intro hz
  have he := rational_dot v v
  rw [hz,zero_dotProduct,h] at he
  push_cast at he
  exact (by positivity : (0:ℚ) < 2^a * 3^b).ne he

theorem norm_unit {v : IV} :
    regular v ↔ rational v ≠ 0 ∧ (rational v ⬝ᵥ rational v)⁻¹ ∈ Z6 := by
  constructor
  · intro h
    have hn := regular_nonzero h
    refine ⟨hn,?_⟩
    obtain ⟨n,b,hb⟩ := support.mp h
    have hh : (6:ℚ)^n = (rational v ⬝ᵥ rational v) * (b : ℚ) := by
      rw [rational_dot]
      exact_mod_cast hb
    exact ⟨n,b,by rw [hh,inv_mul_cancel_left₀ (dot_self_ne_zero hn)]⟩
  rintro ⟨hn,n,b,hb⟩
  have he := congrArg (fun z => (rational v ⬝ᵥ rational v) * z) hb
  rw [mul_inv_cancel_left₀ (dot_self_ne_zero hn),rational_dot] at he
  exact support.mpr ⟨n,b,by exact_mod_cast he⟩

theorem int_mem (i : ℤ) : (i : ℚ) ∈ Z6 := ⟨0,i,by simp⟩

theorem contract {A : M} (h : ∀ i j, A i j ∈ Z6) (a : IV) :
    rational a ⬝ᵥ A *ᵥ rational a ∈ Z6 := by
  apply Z6.sum_mem
  intro i _
  apply Z6.mul_mem (int_mem (a i))
  change (∑ j, A i j * (a j : ℚ)) ∈ Z6
  exact Z6.sum_mem (fun j _ => Z6.mul_mem (h i j) (int_mem (a j)))

theorem recover {v : IV} (hp : Primitive v) (hn : rational v ≠ 0)
    (hg : rot (rational v) hn ∈ Gam) : regular v := by
  obtain ⟨a,ha⟩ := bezout hp
  have he : rational a ⬝ᵥ rational v = 1 := by rw [rational_dot,ha,Int.cast_one]
  have he' : rational v ⬝ᵥ rational a = 1 := (dotProduct_comm _ _).trans he
  have h : ∀ i j, (rotM (rational v)+1) i j ∈ Z6 :=
    fun i j => Z6.add_mem (hg i j) (Proj.good_one.entries i j)
  have h₂ := contract h a
  rw [rotM,sub_add_cancel,smul_mulVec,vecMulVec_mulVec,he',MulOpposite.op_one,one_smul,
    dotProduct_smul,he,smul_eq_mul,mul_one] at h₂
  have hh : (1/2:ℚ) ∈ Z6 := ⟨1,3,by norm_num⟩
  refine norm_unit.mpr ⟨hn,?_⟩
  convert Z6.mul_mem hh h₂ using 1
  ring

end KSProbe.Axes
#print axioms KSProbe.Axes.norm_unit
#print axioms KSProbe.Axes.recover

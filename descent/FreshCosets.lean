import IntegralRepresentative
import LatticeDescent

open Matrix
open scoped Classical
namespace KSProbe.BT.Independent
noncomputable section

variable {A B : Mat} {g h : Gam}

theorem lift_matrix (g : Gam) : ∃ A : Mat, Lift g A := by
  obtain ⟨A,ha,_⟩ := pgl_clear g
  exact ⟨A,ha⟩

theorem unit_integral {g : Gam} {A : Mat} (ha : Lift g A) (hu : IsUnit A.det) :
    (g:SO3) ∈ Octa := by
  obtain ⟨k,hk⟩ := exists_intAt g.property
  induction k with
  | zero => exact (intAt_zero_iff _).mp hk
  | succ k ih =>
    apply ih
    choose a hy using hk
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

theorem proportional (ha : Lift g A) (hb : Lift g B) : Same A B := by
  obtain ⟨C,hc⟩ := lift_matrix g⁻¹
  obtain ⟨s,hs,he⟩ := scalar_id ha hc
  obtain ⟨t,ht,hf⟩ := scalar_id hb hc
  apply Same.remove hc.1
  rw [he,hf]
  exact (Same.scalar hs _).trans (Same.scalar ht _).symm

theorem stabilizer (ha : Lift g A) : Same A 1 ↔ (g:SO3) ∈ Octa := by
  constructor
  · rintro ⟨s,t,U,hs,ht,hu,he⟩
    have h := scale hs ha
    rw [he,one_mul] at h
    exact unit_integral (unscale ht h) hu
  intro hg
  obtain ⟨U,hU,hu⟩ := octa_lift hg
  exact (proportional ha hU).trans (by simpa using Same.change 1 hu)

theorem coset (ha : Lift g A) (hb : Lift h B) :
    Same A B ↔ (g : Gam ⧸ OG) = (h : Gam ⧸ OG) := by
  obtain ⟨C,hc⟩ := lift_matrix g⁻¹
  obtain ⟨s,hs,he⟩ := scalar_id ha hc
  have he' : Same (C*A) 1 := he.symm ▸ Same.scalar hs _
  rw [mkO_eq,← stabilizer (times hc hb)]
  exact ⟨fun h' => (h'.symm.left C).trans he',
    fun h' => Same.remove hc.1 (he'.trans h'.symm)⟩


#print axioms unit_integral
#print axioms coset
end
end KSProbe.BT.Independent

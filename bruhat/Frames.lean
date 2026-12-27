import Centralizer
import IntegralLifts
import IntegralTest
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


variable {A B C : Mat} {g h : Gam}

/-- Full integral bases modulo a common rescaling and a unimodular
change of basis on the right. -/
def Same (A B : Mat) :=
  ∃ (s t : R) (U : Mat), s ≠ 0 ∧ t ≠ 0 ∧ IsUnit U.det ∧ s • A = t • (B*U)

theorem Same.change (A : Mat) (h : IsUnit B.det) : Same (A * B) A :=
  ⟨1,1,B,one_ne_zero,one_ne_zero,h,rfl⟩

theorem Same.rfl (A : Mat) : Same A A :=
  ⟨1,1,1,one_ne_zero,one_ne_zero,by simp,by simp⟩

theorem Same.symm (h : Same A B) : Same B A := by
  obtain ⟨s,t,U,hs,ht,hu,he⟩ := h
  refine ⟨t*U.det,s,U.adjugate,mul_ne_zero ht hu.ne_zero,hs,?_,?_⟩
  · simpa [det_adjugate] using hu
  rw [← smul_mul_assoc,he,smul_mul_assoc,mul_assoc,mul_adjugate,mul_smul_comm,
    mul_one,smul_smul]

theorem Same.trans (h : Same A B) (h' : Same B C) : Same A C := by
  obtain ⟨s,t,U,hs,ht,hu,he⟩ := h
  obtain ⟨u,v,V,hu',hv,hv',hf⟩ := h'
  refine ⟨u*s,t*v,V*U,mul_ne_zero hu' hs,mul_ne_zero ht hv,by rw [det_mul];exact hv'.mul hu,?_⟩
  rw [← smul_smul,he,smul_comm u t,← smul_mul_assoc,hf,smul_mul_assoc,mul_assoc,smul_smul]

theorem Same.left (h : Same A B) (C : Mat) : Same (C*A) (C*B) := by
  obtain ⟨s,t,U,hs,ht,hu,he⟩ := h
  exact ⟨s,t,U,hs,ht,hu,by rw [← mul_smul_comm,he,mul_smul_comm,← mul_assoc]⟩

theorem Same.remove (hc : C.det ≠ 0) (h : Same (C*A) (C*B)) : Same A B := by
  obtain ⟨s,t,U,hs,ht,hu,he⟩ := h
  rw [mul_assoc,← mul_smul_comm,← mul_smul_comm] at he
  exact ⟨s,t,U,hs,ht,hu,cancel hc he⟩

theorem Same.scalar {u : R} (hu : u ≠ 0) (A : Mat) : Same (u • A) A :=
  ⟨1,u,1,one_ne_zero,hu,by simp,by simp⟩

theorem scalar_id (a : Lift g A) (b : Lift (↑(g⁻¹):SO3) B) :
    ∃ z : R, z ≠ 0 ∧ B*A = z • (1:Mat) := by
  have h := times b a
  rw [inv_mul_cancel] at h
  exact central h

theorem proportional (ha : Lift g A) (hb : Lift g B) : Same A B := by
  obtain ⟨C,hc⟩ := all_lift g⁻¹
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
  obtain ⟨C,hc⟩ := all_lift g⁻¹
  obtain ⟨s,hs,he⟩ := scalar_id ha hc
  have he' : Same (C*A) 1 := he.symm ▸ Same.scalar hs _
  rw [mkO_eq,← stabilizer (times hc hb)]
  exact ⟨fun h' => (h'.symm.left C).trans he',
    fun h' => Same.remove hc.1 (he'.trans h'.symm)⟩

#print axioms proportional
#print axioms stabilizer
#print axioms coset
end
end KSProbe.BT

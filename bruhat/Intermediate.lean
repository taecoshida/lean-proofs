import LatticeClass
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


variable {A B C H : Mat}

/-- Distinct classes admitting representatives between L and 3L. -/
def nextTo (X Y : Vertex) :=
  X ≠ Y ∧ ∃ (A B : Mat) (ha : A.det ≠ 0) (hb : B.det ≠ 0),
    X = vertex A ha ∧ Y = vertex B hb ∧ lattice ((3:R) • A) ⊆ lattice B ∧ lattice B ⊆ lattice A

theorem adjacent_data {ha : A.det ≠ 0} {hb : B.det ≠ 0}
    (hn : nextTo (vertex A ha) (vertex B hb)) :
    ∃ C H : Mat, Same B (A*C) ∧ C*H = (3:R) • (1:Mat) := by
  obtain ⟨_,F,G,hf,_,hx,hy,hl,hr⟩ := hn
  obtain ⟨C,rfl⟩ := contains_iff.mp hr
  obtain ⟨H,he⟩ := contains_iff.mp hl
  have h : C*H = (3:R) • (1:Mat) := cancel hf (by rw [← mul_assoc,← he,mul_smul_comm,mul_one])
  obtain ⟨s,t,U,hs,ht,hu,hu'⟩ := (vertex_eq.mp hx).symm
  refine ⟨U*C,H*U⁻¹,(vertex_eq.mp hy).trans ?_,?_⟩
  · exact ⟨s,t,1,hs,ht,by simp,by rw [mul_one,← smul_mul_assoc,hu',smul_mul_assoc,mul_assoc]⟩
  · rw [mul_assoc,← mul_assoc C,h,smul_mul_assoc,one_mul,mul_smul_comm,mul_nonsing_inv _ hu]

theorem step_factor (he : C * H = (3:R) • (1:Mat)) (hc : ¬IsUnit C.det)
    (hh : ¬IsUnit H.det) : ∃ i U, C = D i * U ∧ IsUnit U.det := by
  obtain ⟨i,U,rfl⟩ := first_factor hc
  obtain ⟨j,V,rfl⟩ := first_factor hh
  have h := congrArg Matrix.det he
  rw [det_mul,det_mul,det_mul,D_det,D_det,det_smul,det_one,Fintype.card_fin,mul_one] at h
  have hm : U.det * V.det = 1 := by
    apply mul_left_cancel₀ (show (3:R)^2 ≠ 0 by norm_num)
    conv_rhs => rw [mul_one,← h]
    ring
  exact ⟨i,U,rfl,⟨⟨U.det,V.det,hm,by rw [mul_comm,hm]⟩,rfl⟩⟩

theorem adjacent_factor {ha : A.det ≠ 0} {hb : B.det ≠ 0}
    (hn : nextTo (vertex A ha) (vertex B hb)) : ∃ i, Same B (A * D i) := by
  obtain ⟨C,H,hc,he⟩ := adjacent_data hn
  have h₀ : ¬Same B A := fun h => hn.1 (vertex_eq.mpr h.symm)
  have h₁ : ¬IsUnit C.det := fun h => h₀ (hc.trans (Same.change A h))
  have h₂ : ¬IsUnit H.det := by
    intro h
    apply h₀
    refine hc.trans ((Same.change (A*C) h).symm.trans ?_)
    rw [mul_assoc,he,mul_smul_comm,mul_one]
    exact Same.scalar (by norm_num) _
  obtain ⟨i,U,rfl,hu⟩ := step_factor he h₁ h₂
  rw [← mul_assoc] at hc
  exact ⟨i,hc.trans (Same.change _ hu)⟩

#print axioms adjacent_factor
end
end KSProbe.BT

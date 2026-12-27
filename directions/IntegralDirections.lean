import Dictionary
import PHYSICS_NOGO_C01_LEAN_R2_MAIN
/-! Relating the integer vector and projective formulations. -/
open Matrix
namespace KSProbe.Axes
open scoped LinearAlgebra.Projectivization

theorem norm_divides {v w : IV} (hv : rational v ≠ 0) (hw : rational w ≠ 0)
    (hp : Primitive v) (he : Projectivization.mk ℚ (rational v) hv =
    Projectivization.mk ℚ (rational w) hw) : (v ⬝ᵥ v) ∣ (w ⬝ᵥ w) := by
  obtain ⟨a,ha⟩ := bezout hp
  obtain ⟨b,hb⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp he.symm
  have hf : rational a ⬝ᵥ rational v = 1 := by rw [rational_dot,ha,Int.cast_one]
  have hh : ((a ⬝ᵥ w : ℤ) : ℚ) = b := by
    rw [← rational_dot,← hb,dotProduct_smul,hf,smul_eq_mul,mul_one]
  refine ⟨(a ⬝ᵥ w)^2,?_⟩
  have h : ((w ⬝ᵥ w : ℤ) : ℚ) = ((v ⬝ᵥ v : ℤ) : ℚ) * ((a ⬝ᵥ w : ℤ) : ℚ)^2 := by
    rw [hh,← rational_dot,← rational_dot,← hb,smul_dotProduct,dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  exact_mod_cast h

theorem mk_regular {v : IV} (hv : rational v ≠ 0) (hr : regular v) :
    Projectivization.mk ℚ (rational v) hv ∈ S36 := by
  obtain ⟨w,hp,d,hd,he⟩ := reduce hv
  have hh : rational v = (d:ℚ) • rational w := by rw [he,scale]
  have hw : rational w ≠ 0 := by
    intro h
    rw [h,smul_zero] at hh
    exact hv hh
  have eq := (Projectivization.mk_eq_mk_iff' ℚ _ _ hv hw).mpr ⟨d,hh.symm⟩
  obtain ⟨n,hn⟩ := support.mp hr
  exact ⟨w,hw,hp,eq,support.mpr ⟨n,(norm_divides hw hv hp eq.symm).trans hn⟩⟩

theorem integer_directions (p : Dir) :
    p ∈ S36 ↔ ∃ (v : IV) (h : rational v ≠ 0),
      p = Projectivization.mk ℚ (rational v) h ∧
      (rational v ⬝ᵥ rational v)⁻¹ ∈ Z6 := by
  constructor
  · rintro ⟨v,h,_,e,hr⟩
    exact ⟨v,h,e,(norm_unit.mp hr).2⟩
  · rintro ⟨v,h,rfl,hr⟩
    exact mk_regular h (norm_unit.mpr ⟨h,hr⟩)

theorem no_four {v : IV} (hp : Primitive v) : ¬ (4 : ℤ) ∣ (v ⬝ᵥ v) := by
  intro h
  rw [dotProduct,Fin.sum_univ_three] at h
  obtain ⟨h₀,h₁,h₂⟩ := even_of_four_dvd h
  have ht := hp 2 (by intro i; fin_cases i; exacts [h₀,h₁,h₂])
  norm_num [Int.isUnit_iff_natAbs_eq] at ht

theorem exponent {v : IV} (hp : Primitive v) {a b : ℕ} (h : v ⬝ᵥ v = 2^a * 3^b) :
    a = 0 ∨ a = 1 := by
  by_contra hn
  apply no_four hp
  rw [h]
  exact dvd_mul_of_dvd_left (show (2:ℤ)^2 ∣ 2^a from pow_dvd_pow 2 (by omega)) _

end KSProbe.Axes
#print axioms KSProbe.Axes.norm_divides
#print axioms KSProbe.Axes.integer_directions
#print axioms KSProbe.Axes.exponent

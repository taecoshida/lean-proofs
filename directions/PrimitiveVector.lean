import HalfTurns
/-! Integral representatives and their Bézout certificates. -/
open Matrix Finset
namespace KSProbe.Axes
abbrev IV := Fin 3 → ℤ
def rational (v : IV) : V := fun i => (v i : ℚ)

theorem clear_den (x : V) :
    ∃ v : IV, ∃ a : ℚ, a ≠ 0 ∧ rational v = a • x := by
  let D := ∏ i, (x i).den
  have hd : D ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => (x i).den_nz)
  have hdv (i : Fin 3) : (x i).den ∣ D :=
    dvd_prod_of_mem (fun j => (x j).den) (mem_univ i)
  choose b hb using hdv
  refine ⟨fun i => (x i).num * b i, D, by exact_mod_cast hd, ?_⟩
  funext i
  change ((↑((x i).num * (b i : ℤ))) : ℚ) = D * x i
  rw [hb i]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

theorem common (v : IV) :
    ∃ d : ℤ, (∀ i, d ∣ v i) ∧ ∃ a : IV, a ⬝ᵥ v = d := by
  let t := (Int.gcd (v 0) (v 1) : ℤ)
  refine ⟨Int.gcd t (v 2), ?_, ?_⟩
  · intro i
    fin_cases i
    · exact (Int.gcd_dvd_left t (v 2)).trans (Int.gcd_dvd_left (v 0) (v 1))
    · exact (Int.gcd_dvd_left t (v 2)).trans (Int.gcd_dvd_right (v 0) (v 1))
    · exact Int.gcd_dvd_right t (v 2)
  · refine ⟨![Int.gcdA (v 0) (v 1) * Int.gcdA t (v 2),
      Int.gcdB (v 0) (v 1) * Int.gcdA t (v 2),Int.gcdB t (v 2)], ?_⟩
    rw [Int.gcd_eq_gcd_ab t (v 2)]
    have h : t = v 0 * Int.gcdA (v 0) (v 1) + v 1 * Int.gcdB (v 0) (v 1) :=
      Int.gcd_eq_gcd_ab _ _
    rw [dotProduct,Fin.sum_univ_three]
    change (v 0).gcdA (v 1) * t.gcdA (v 2) * v 0 +
      (v 0).gcdB (v 1) * t.gcdA (v 2) * v 1 + t.gcdB (v 2) * v 2 = _
    linear_combination - Int.gcdA t (v 2) * h

theorem primitive_of_bezout {a v : IV} (h : a ⬝ᵥ v = 1) : Primitive v := by
  intro d hd
  rw [isUnit_iff_dvd_one,← h]
  exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right (hd i) _)

theorem bezout {v : IV} (hv : Primitive v) : ∃ a : IV, a ⬝ᵥ v = 1 := by
  obtain ⟨d,hd,a,ha⟩ := common v
  obtain ⟨t,ht⟩ := (hv d hd).dvd (a:=1)
  exact ⟨t • a,by rw [smul_dotProduct,ha,smul_eq_mul,mul_comm,← ht]⟩

theorem reduce {v : IV} (hv : rational v ≠ 0) :
    ∃ w : IV, Primitive w ∧ ∃ d : ℤ, d ≠ 0 ∧ v = d • w := by
  obtain ⟨d,hd,a,ha⟩ := common v
  choose w hw using hd
  have he : v = d • w := funext hw
  have hn : d ≠ 0 := by
    intro e
    rw [e,zero_smul] at he
    exact hv (by simp [he]; rfl)
  refine ⟨w,primitive_of_bezout (a:=a) ?_,d,hn,he⟩
  rw [he,dotProduct_smul,smul_eq_mul] at ha
  exact mul_left_cancel₀ hn (ha.trans (mul_one d).symm)

theorem scale (v : IV) (d : ℤ) : rational (d • v) = (d : ℚ) • rational v := by
  funext i
  simp [rational]

theorem integral_axis {x : V} (hx : x ≠ 0) :
    ∃ v : IV, Primitive v ∧ rational v ≠ 0 ∧ ∃ a : ℚ, a ≠ 0 ∧ x = a • rational v := by
  obtain ⟨v,b,hb,h⟩ := clear_den x
  have hn : rational v ≠ 0 := h.symm ▸ smul_ne_zero hb hx
  obtain ⟨w,hw,d,hd,he⟩ := reduce hn
  rw [he,scale] at h hn
  refine ⟨w,hw,fun e => hn (by rw [e,smul_zero]),b⁻¹*d,
    mul_ne_zero (inv_ne_zero hb) (by exact_mod_cast hd),?_⟩
  rw [mul_smul,h,inv_smul_smul₀ hb]

end KSProbe.Axes
#print axioms KSProbe.Axes.bezout
#print axioms KSProbe.Axes.integral_axis

import Center
import Eleven

/-! All eight local minima and the full necessary divisor, including
the necessary direction for simultaneous local splitting. -/
namespace PteEleven
open LargePrimes Polynomial

theorem bound_of_reduction {p : ℕ} [Fact p.Prime]
    (kill : ∀ {S T : Multiset (ZMod p)} {c : ZMod p}, S.card = 11 → T.card = 11 →
      rootPoly S - rootPoly T = C c → c ≠ 0 → False) :
    ∀ v ∈ constantValuations p, 1 ≤ v := by
  rintro v ⟨A,B,c,h,rfl⟩
  by_contra! h0
  obtain ⟨e,hc⟩ := reduction h (by omega)
  exact kill (by rw [Multiset.card_map,h.1]) (by rw [Multiset.card_map,h.2.1]) e hc

theorem min11 : IsLeast (constantValuations 11) 1 := by
  refine ⟨attainment.1,?_⟩
  rintro v ⟨A,B,c,h,rfl⟩
  by_contra! h0
  exact no11 h (by omega)

theorem min13 : IsLeast (constantValuations 13) 1 :=
  ⟨attainment.2.1,bound_of_reduction no13⟩
theorem min17 : IsLeast (constantValuations 17) 1 :=
  ⟨attainment.2.2.1,bound_of_reduction no17⟩
theorem min19 : IsLeast (constantValuations 19) 1 :=
  ⟨attainment.2.2.2,bound_of_reduction no19⟩

theorem eight_minima :
    IsLeast (constantValuations 2) 11 ∧ IsLeast (constantValuations 3) 6 ∧
    IsLeast (constantValuations 5) 3 ∧ IsLeast (constantValuations 7) 2 ∧
    IsLeast (constantValuations 11) 1 ∧ IsLeast (constantValuations 13) 1 ∧
    IsLeast (constantValuations 17) 1 ∧ IsLeast (constantValuations 19) 1 :=
  ⟨dyadic_minimum,triadic_minimum,minima_at_five_and_seven.1,minima_at_five_and_seven.2,
   min11,min13,min17,min19⟩

def localPair (p : ℕ) [Fact p.Prime] (c : ℤ) :=
  ∃ A B : Multiset ℤ_[p], IsIdealPair A B (c:ℤ_[p])

theorem dvd_local {p k : ℕ} [Fact p.Prime] {c : ℤ}
    (hb : IsLeast (constantValuations p) k) (h : localPair p c) : (p:ℤ)^k ∣ c := by
  obtain ⟨A,B,h⟩ := h
  have hc := h.2.2.1
  have hv := hb.2 (show (c : ℤ_[p]).valuation ∈ constantValuations p from ⟨A,B,_,h,rfl⟩)
  rw [← PadicInt.norm_int_le_pow_iff_dvd (p := p),PadicInt.norm_le_pow_iff_le_valuation _ hc]
  exact hv

theorem local_necessity {c : ℤ}
    (h2 : localPair 2 c) (h3 : localPair 3 c) (h5 : localPair 5 c) (h7 : localPair 7 c)
    (h11 : localPair 11 c) (h13 : localPair 13 c) (h17 : localPair 17 c) (h19 : localPair 19 c) :
    (422378820864000:ℤ) ∣ c := by
  have d2 := dvd_local dyadic_minimum h2
  have co3 : IsCoprime ((2:ℤ)^11) (3^6) := by rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
  have d3 := co3.mul_dvd d2 (dvd_local triadic_minimum h3)
  have co5 : IsCoprime ((2:ℤ)^11*3^6) (5^3) := by rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
  have d5 := co5.mul_dvd d3 (dvd_local minima_at_five_and_seven.1 h5)
  have co7 : IsCoprime ((2:ℤ)^11*3^6*5^3) (7^2) := by rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
  have d7 := co7.mul_dvd d5 (dvd_local minima_at_five_and_seven.2 h7)
  have co11 : IsCoprime ((2:ℤ)^11*3^6*5^3*7^2) (11^1) := by rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
  have d11 := co11.mul_dvd d7 (dvd_local min11 h11)
  have co13 : IsCoprime ((2:ℤ)^11*3^6*5^3*7^2*11^1) (13^1) := by rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
  have d13 := co13.mul_dvd d11 (dvd_local min13 h13)
  have co17 : IsCoprime ((2:ℤ)^11*3^6*5^3*7^2*11^1*13^1) (17^1) := by rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
  have d17 := co17.mul_dvd d13 (dvd_local min17 h17)
  have co19 : IsCoprime ((2:ℤ)^11*3^6*5^3*7^2*11^1*13^1*17^1) (19^1) := by rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
  have d19 := co19.mul_dvd d17 (dvd_local min19 h19)
  norm_num at d19
  exact d19

theorem localize {A B : Multiset ℤ} {c : ℤ} (h : IsIdealPair A B c)
    (p : ℕ) [Fact p.Prime] : localPair p c := by
  have f : rootPoly A - rootPoly B = C c := h.2.2.2
  have e := congrArg (Polynomial.map (Int.castRingHom ℤ_[p])) f
  rw [Polynomial.map_sub,rootPoly_map,rootPoly_map,map_C] at e
  refine ⟨A.map (Int.castRingHom ℤ_[p]),B.map (Int.castRingHom ℤ_[p]),
    by rw [Multiset.card_map,h.1],by rw [Multiset.card_map,h.2.1],?_,e⟩
  exact_mod_cast h.2.2.1

theorem full_divisor (A B : Multiset ℤ) (c : ℤ) (h : IsIdealPair A B c) :
    422378820864000 ∣ c :=
  local_necessity (localize h _) (localize h _) (localize h _) (localize h _)
    (localize h _) (localize h _) (localize h _) (localize h _)

end PteEleven
#print axioms PteEleven.eight_minima
#print axioms PteEleven.local_necessity
#print axioms PteEleven.full_divisor

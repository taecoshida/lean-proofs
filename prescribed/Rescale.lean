import Scale

/-! A power map on units transports the base certificate to any
constant with the same valuation. -/
namespace PteEleven
variable {p : ℕ} [hp : Fact p.Prime] {K e j l : ℕ} {c : ℤ}

theorem unit_power (hK : 0 < K) (hj : j*11 = (p^(K-1)*(p-1))*l+1)
    {z : ℤ} (hz : IsCoprime (p:ℤ) z) : (z^j)^11 ≡ z [ZMOD (p:ℤ)^K] := by
  let R := ZMod (p^K)
  have h1 := (hz.pow_left (m:=K)).map (Int.castRingHom R)
  have h2 : IsUnit (z:R) := by
    change IsCoprime (((p:ℤ)^K : ℤ) : R) (z:R) at h1
    rw [show (((p:ℤ)^K : ℤ) : R) = 0 by
      simpa only [R, Nat.cast_pow,Int.cast_pow,Int.cast_natCast] using ZMod.natCast_self (p^K)] at h1
    exact isCoprime_zero_left.mp h1
  have h3 : (z:R)^((p^K).totient) = 1 := by
    obtain ⟨a,ha⟩ := h2
    rw [← ha]
    exact congrArg (fun u : Rˣ => (u:R)) (ZMod.pow_totient a)
  rw [← Nat.cast_pow,← ZMod.intCast_eq_intCast_iff,Int.cast_pow,Int.cast_pow,
    ← pow_mul,hj,← Nat.totient_prime_pow hp.out hK,pow_succ,pow_mul,h3,one_pow,one_mul]

theorem scale_unit {L : List ℤ} {r : Fin 11 → ℤ} {d : Fin 11 → ℕ}
    (hK : 0 < K) (hj : j*11 = (p^(K-1)*(p-1))*l+1)
    (hL : L.length = 11) (cert : Certificate p L ((p:ℤ)^e) 11 r d)
    (hd : ∀ i, 2*d i+1 ≤ K) (hc : (p:ℤ)^e ∣ c) (hn : ¬(p:ℤ)^(e+1) ∣ c) :
    GoodAt p K c := by
  obtain ⟨z,rfl⟩ := hc
  have hz : IsCoprime (p:ℤ) z := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.out.coprime_iff_not_dvd]
    intro h
    apply hn; rw [pow_succ]; exact mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  have ht := unit_power hK hj hz
  refine of_cert (by rw [List.length_map,hL]) (scale_cert hL cert (hz.pow_right (n:=j))) hd ?_
  rw [mul_comm ((p:ℤ)^e) z]
  exact ht.mul_right _

end PteEleven
#print axioms PteEleven.scale_unit

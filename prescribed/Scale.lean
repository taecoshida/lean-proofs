import Distinct

/-! A local certificate persists under simultaneous unit scaling
and entrywise congruence of the integer roots. -/
namespace PteEleven
open Polynomial

theorem values_congr {m : ℤ} {L L' : List ℤ} (h : List.Forall₂ (Int.ModEq m) L L') (x : ℤ) :
    value x L ≡ value x L' [ZMOD m] ∧ slope x L ≡ slope x L' [ZMOD m] := by
  induction h with
  | nil => exact ⟨.refl _,.refl _⟩
  | cons h _ ih =>
    exact ⟨((Int.ModEq.refl _).sub h).mul ih.1,ih.1.add (((Int.ModEq.refl _).sub h).mul ih.2)⟩

theorem values_scaled (u x : ℤ) (L : List ℤ) :
    value (u*x) (L.map (u*·)) = u^L.length * value x L ∧
    u * slope (u*x) (L.map (u*·)) = u^L.length * slope x L := by
  induction L with
  | nil => simp [value,slope]
  | cons a L ih =>
    simp only [List.map_cons,List.length_cons,value,slope,ih.1,pow_succ]
    constructor
    · ring
    · linear_combination (u*x-u*a)*ih.2

theorem dvd_unit {p u : ℤ} (h : IsCoprime p u) (j k : ℕ) (x : ℤ) :
    p^k ∣ u^j*x ↔ p^k ∣ x :=
  ⟨h.pow.dvd_of_dvd_mul_left, fun hx => dvd_mul_of_dvd_right hx _⟩

theorem scale_cert {p : ℕ} {L : List ℤ} {c : ℤ} {r : Fin 11 → ℤ} {d : Fin 11 → ℕ}
    (hL : L.length = 11) (cert : Certificate p L c 11 r d)
    {u : ℤ} (h : IsCoprime (p:ℤ) u) :
    Certificate p (L.map (u*·)) (u^11*c) 11 (fun i => u*r i) d := by
  constructor
  · intro i
    obtain ⟨h₁,h₂,h₃⟩ := cert.1 i
    obtain ⟨hv,hs⟩ := values_scaled u (r i) L
    rw [hL] at hv hs
    have he (k : ℕ) : (p:ℤ)^k ∣ slope (u*r i) (L.map (u*·)) ↔ (p:ℤ)^k ∣ slope (r i) L := by
      rw [← dvd_unit h 1 k, pow_one,hs,dvd_unit h]
    rw [hv,← mul_sub,he,he]
    exact ⟨dvd_mul_of_dvd_right h₁ _,h₂,h₃⟩
  · intro i j hij
    rw [← mul_sub]
    exact fun he => cert.2 i j hij (h.pow_left.dvd_of_dvd_mul_left he)

theorem move_cert {p K : ℕ} {L L' : List ℤ} {c c' : ℤ} {r : Fin 11 → ℤ} {d : Fin 11 → ℕ}
    (cert : Certificate p L c 11 r d) (hd : ∀ i, 2*d i+1 ≤ K)
    (h : List.Forall₂ (Int.ModEq ((p:ℤ)^K)) L L') (he : c ≡ c' [ZMOD (p:ℤ)^K]) :
    Certificate p L' c' 11 r d := by
  refine ⟨fun i => ?_,cert.2⟩
  obtain ⟨h₁,h₂,h₃⟩ := cert.1 i
  obtain ⟨hv,hs⟩ := values_congr h (r i)
  have := hd i
  exact ⟨((hv.sub he).of_dvd (pow_dvd_pow _ this)).dvd_iff.mp h₁,
    (hs.of_dvd (pow_dvd_pow _ (show d i ≤ K by omega))).dvd_iff.mp h₂,
    fun h0 => h₃ ((hs.of_dvd (pow_dvd_pow _ (show d i+1 ≤ K by omega))).dvd_iff.mpr h0)⟩

def GoodAt (p K : ℕ) [Fact p.Prime] (c : ℤ) :=
  ∃ a : Fin 11 → ℤ, ∀ b : Fin 11 → ℤ, (∀ i, a i ≡ b i [ZMOD (p:ℤ)^K]) →
    splitsAt p (List.ofFn b) c

theorem of_cert {p K : ℕ} [Fact p.Prime] {L : List ℤ} {c c' : ℤ}
    {r : Fin 11 → ℤ} {d : Fin 11 → ℕ}
    (hL : L.length = 11) (cert : Certificate p L c 11 r d) (hd : ∀ i, 2*d i+1 ≤ K)
    (he : c ≡ c' [ZMOD (p:ℤ)^K]) : GoodAt p K c' := by
  let a : Fin 11 → ℤ := fun i => L.get (i.cast hL.symm)
  have ha : List.ofFn a = L := by
    apply List.ext_getElem
    · simpa using hL.symm
    · intro i hi hi'; rw [List.getElem_ofFn]; rfl
  refine ⟨a,fun b hb => ?_⟩
  have re : List.Forall₂ (Int.ModEq ((p:ℤ)^K)) L (List.ofFn b) := by
    rw [← ha,List.forall₂_iff_get]
    refine ⟨by simp,?_⟩
    intro i hi hi'
    rw [List.get_ofFn,List.get_ofFn]; exact hb _
  exact distinct_partner (by simp) (by decide) (move_cert cert hd re he)

end PteEleven
#print axioms PteEleven.scale_cert
#print axioms PteEleven.of_cert

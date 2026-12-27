import Residues

/-! At 11 the moment conditions force each multiset into one residue
class. A cubic flat at both classes distinguishes them modulo 121. -/
namespace PteEleven
open Polynomial LargePrimes PadicInt

theorem reduction {p : ℕ} [Fact p.Prime] {A B : Multiset ℤ_[p]} {c : ℤ_[p]}
    (h : IsIdealPair A B c) (hv : c.valuation = 0) :
    rootPoly (A.map toZMod) - rootPoly (B.map toZMod) = C (toZMod c) ∧ toZMod c ≠ 0 := by
  have e : rootPoly A - rootPoly B = C c := h.2.2.2
  have ee := congrArg (Polynomial.map toZMod) e
  rw [Polynomial.map_sub,rootPoly_map,rootPoly_map,map_C] at ee
  exact ⟨ee,toZMod_ne_zero_of_valuation h.2.2.1 hv⟩

theorem constant_class {S T : Multiset (ZMod 11)} {c : ZMod 11}
    (hs : S.card = 11) (ht : T.card = 11) (he : rootPoly S - rootPoly T = C c) (hc : c ≠ 0)
    {x : ZMod 11} (hx : x ∈ S) : x ∉ T ∧ ∀ y ∈ S, x = y := by
  have h0 : x ∉ T := by
    intro h
    have e := congrArg (Polynomial.eval x) he
    rw [eval_sub,rootPoly_eval_mem hx,rootPoly_eval_mem h,eval_C,sub_zero] at e
    exact hc e.symm
  obtain ⟨a,_,ha⟩ := high_degree le_rfl hs ht he
  have hh := ha x
  simp only [imbalance,Multiset.count_eq_zero.mpr h0,Nat.cast_zero,sub_zero,Nat.sub_self,
    Finset.range_zero,Finset.sum_empty] at hh
  have h1 := (ZMod.natCast_eq_zero_iff _ _).mp hh
  have h2 := Nat.le_of_dvd (Multiset.count_pos.mpr hx) h1
  exact ⟨h0,Multiset.count_eq_card.mp (le_antisymm (Multiset.count_le_card x S) (by omega))⟩

noncomputable def cubic (a b x : ℤ_[11]) := (x-a)^2*(3*(b-a)-2*(x-a))

theorem cubic_sum (a b : ℤ_[11]) (S : Multiset ℤ_[11]) :
    (S.map (cubic a b)).sum = (-2)*moment S 3 + 3*(a+b)*moment S 2 -
      6*a*b*moment S 1 + (S.card:ℤ_[11]) * a^2 * (3*b-a) := by
  induction S using Multiset.induction_on with
  | empty => simp [moment]
  | cons x S ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.card_cons,Nat.cast_succ]
    simp only [moment,Multiset.map_cons,Multiset.sum_cons,cubic]; ring

theorem no11 {A B : Multiset ℤ_[11]} {c : ℤ_[11]}
    (h : IsIdealPair A B c) (hv : c.valuation = 0) : False := by
  obtain ⟨e,hc⟩ := reduction h hv
  have hA := h.1
  have hB := h.2.1
  have hA' : (A.map toZMod).card = 11 := by rw [Multiset.card_map,hA]
  have hB' : (B.map toZMod).card = 11 := by rw [Multiset.card_map,hB]
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (show 0 < A.card by omega))
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (show 0 < B.card by omega))
  obtain ⟨hd,hs⟩ := constant_class hA' hB' e hc (Multiset.mem_map_of_mem toZMod ha)
  have e' : rootPoly (B.map toZMod) - rootPoly (A.map toZMod) = C (-(toZMod c)) := by
    rw [map_neg,← e,neg_sub]
  obtain ⟨_,ht⟩ := constant_class hB' hA' e' (neg_ne_zero.mpr hc) (Multiset.mem_map_of_mem toZMod hb)
  have ha0 : (11:ℤ_[11])^2 ∣ (A.map (cubic a b)).sum := by
    apply Multiset.dvd_sum
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
    have h1 : (11:ℤ_[11]) ∣ x-a := by
      have hh := hs _ (Multiset.mem_map_of_mem toZMod hx)
      have h11 : ((11:ℕ):ℤ_[11]) ∣ x-a := toZMod_eq_zero.mp (by rw [map_sub,hh,sub_self])
      simpa using h11
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h1 2) _
  have hb0 : (11:ℤ_[11])^2 ∣ (B.map (fun x => (b-a)^3 - cubic a b x)).sum := by
    apply Multiset.dvd_sum
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
    have h1 : (11:ℤ_[11]) ∣ b-x := by
      have hh := ht _ (Multiset.mem_map_of_mem toZMod hx)
      have h11 : ((11:ℕ):ℤ_[11]) ∣ b-x := toZMod_eq_zero.mp (by rw [map_sub,hh,sub_self])
      simpa using h11
    rw [show (b-a)^3-cubic a b x = (b-x)^2*((b-a)+2*(x-a)) by unfold cubic; ring]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h1 2) _
  have hm := (moments hA hB (c:=c) h.2.2.2).1
  have heq : (A.map (cubic a b)).sum = (B.map (cubic a b)).sum := by
    rw [cubic_sum,cubic_sum,hA,hB,hm 1 (by decide),hm 2 (by decide),hm 3 (by decide)]
  rw [heq] at ha0
  rw [Multiset.sum_map_sub] at hb0
  have hsum := dvd_add hb0 ha0
  rw [sub_add_cancel] at hsum
  have hall : (11:ℤ_[11])*11 ∣ 11*(b-a)^3 := by
    simp [hB] at hsum
    convert hsum using 1 <;> ring
  have he := (mul_dvd_mul_iff_left (by norm_num : (11:ℤ_[11]) ≠ 0)).mp hall
  have he' := (toZMod_eq_zero (p:=11)).mpr (show ((11:ℕ):ℤ_[11]) ∣ (b-a)^3 by simpa using he)
  rw [map_pow,map_sub] at he'
  have hne : toZMod b ≠ toZMod a := fun h => hd (h ▸ Multiset.mem_map_of_mem toZMod hb)
  exact pow_ne_zero 3 (sub_ne_zero.mpr hne) he'

end PteEleven
#print axioms PteEleven.no11

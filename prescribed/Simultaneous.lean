import SplitReal

/-! Prescribing an arbitrary nonzero constant. The integer root
multiset A is shared by all completions. The shifted roots may vary. -/
namespace PteEleven
open LargePrimes

def eightPlaces (A : Multiset ℤ) (c : ℤ) :=
  splitsAt 2 A c ∧ splitsAt 3 A c ∧ splitsAt 5 A c ∧ splitsAt 7 A c ∧
  splitsAt 11 A c ∧ splitsAt 13 A c ∧ splitsAt 17 A c ∧ splitsAt 19 A c

def simultaneous (c : ℤ) :=
  ∃ A : Multiset ℤ, A.card = 11 ∧ A.Nodup ∧ realSplit A c ∧ noRational A c ∧ eightPlaces A c

theorem at_to_pair {A : Multiset ℤ} {c : ℤ} (hA : A.card = 11) (h0 : c ≠ 0)
    {p : ℕ} [Fact p.Prime] (h : splitsAt p A c) : localPair p c := by
  obtain ⟨B,hB,_,he⟩ := h
  exact ⟨_,B,by rw [Multiset.card_map,hA],hB,by exact_mod_cast h0,he⟩

theorem necessity {A : Multiset ℤ} {c : ℤ} (hA : A.card = 11) (h0 : c ≠ 0)
    (h : eightPlaces A c) : M ∣ c := by
  obtain ⟨a,b,d,e,f,g,i,j⟩ := h
  exact local_necessity (at_to_pair hA h0 a) (at_to_pair hA h0 b) (at_to_pair hA h0 d)
    (at_to_pair hA h0 e) (at_to_pair hA h0 f) (at_to_pair hA h0 g)
    (at_to_pair hA h0 i) (at_to_pair hA h0 j)

/-- Stronger sufficiency, including every larger prime dividing c. -/
theorem sufficiency (c : ℤ) (h0 : c ≠ 0) (h : M ∣ c) :
    ∃ A : Multiset ℤ, A.card = 11 ∧ A.Nodup ∧ realSplit A c ∧ noRational A c ∧
      eightPlaces A c ∧ ∀ (p : ℕ) [Fact p.Prime], 19 < p → (p:ℤ) ∣ c → splitsAt p A c := by
  obtain ⟨a,ha,h2,h3,h5,h7,hd⟩ := all_places h0 h
  obtain ⟨hn,hr,hq⟩ := real_places ha h0
  refine ⟨List.ofFn a,by rw [Multiset.coe_card,List.length_ofFn],hn,hr,hq,
    ⟨h2,h3,h5,h7,?_,?_,?_,?_⟩,fun p _ hp he => hd p (by omega) he⟩
  · exact hd 11 (by decide) ((show ((11:ℕ):ℤ) ∣ M by decide).trans h)
  · exact hd 13 (by decide) ((show ((13:ℕ):ℤ) ∣ M by decide).trans h)
  · exact hd 17 (by decide) ((show ((17:ℕ):ℤ) ∣ M by decide).trans h)
  · exact hd 19 (by decide) ((show ((19:ℕ):ℤ) ∣ M by decide).trans h)

theorem prescribed_constant (c : ℤ) (h0 : c ≠ 0) : 422378820864000 ∣ c ↔ simultaneous c := by
  constructor
  · intro h
    obtain ⟨A,ha,hn,hr,hq,hp,_⟩ := sufficiency c h0 h
    exact ⟨A,ha,hn,hr,hq,hp⟩
  · rintro ⟨A,ha,_,_,_,hp⟩
    exact necessity ha h0 hp

theorem repetitions_allowed (c : ℤ) (h0 : c ≠ 0) :
    422378820864000 ∣ c ↔
      ∃ A : Multiset ℤ, A.card = 11 ∧ realSplit A c ∧ noRational A c ∧ eightPlaces A c := by
  constructor
  · intro h
    obtain ⟨A,ha,_,hr,hq,hp⟩ := (prescribed_constant c h0).mp h
    exact ⟨A,ha,hr,hq,hp⟩
  · rintro ⟨A,ha,_,_,hp⟩
    exact necessity ha h0 hp

theorem common_witness : simultaneous 422378820864000 :=
  (prescribed_constant _ (by decide)).mp dvd_rfl

end PteEleven
#print PteEleven.simultaneous
#print axioms PteEleven.sufficiency
#print axioms PteEleven.prescribed_constant
#print axioms PteEleven.repetitions_allowed
#print axioms PteEleven.common_witness

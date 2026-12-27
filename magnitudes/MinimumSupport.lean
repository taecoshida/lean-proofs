import PairBridge
import AllPairs

/-! The actual minimum over critical primitive circuits of dimension three.
The predicates use rational supported kernels as in the line-sum project. -/
namespace GQ.CriticalSupport
open Finset

def sizes (q : ℕ) : Set ℕ :=
  {k | ∃ (g : Grid q (Fin 3) → ℤ) (m H : ℤ), Profile m H g ∧ 0 < m ∧
    (((q-1)/2 : ℕ) : ℤ)*H = ((((q-1)/2 : ℕ) : ℤ)+1)*m ∧
    (univ.filter fun x => g x ≠ 0).card = k}

noncomputable def sMin (q : ℕ) := sInf (sizes q)

/-- Theorem 1C. In particular the minimum is attained. -/
theorem support_interval {q : ℕ} (hq : 5 ≤ q) :
    sMin q ∈ sizes q ∧ 8*((q-1)/2)+4 ≤ sMin q ∧ sMin q ≤ 36*((q-1)/2)-16 := by
  let r := (q-1)/2
  have hr : 2 ≤ r := by unfold r; omega
  obtain ⟨g,hg,hu⟩ := HexMin.compact_support hr (by unfold r; omega : 2*r+1 ≤ q)
  let k := (univ.filter fun x => g x ≠ 0).card
  have hk : k ∈ sizes q := ⟨g,r,(r:ℤ)+1,hg,by omega,mul_comm _ _,rfl⟩
  have h : sMin q ∈ sizes q := Nat.sInf_mem (s:=sizes q) ⟨k,hk⟩
  refine ⟨h,?_,(Nat.sInf_le (s:=sizes q) hk).trans hu⟩
  obtain ⟨f,m,H,hf,hm,he,hs⟩ := h
  have hl := support hf hm he
  rw [hs] at hl
  norm_num at hl
  omega

/-- Explicit linear witnesses for the asymptotic claim. -/
theorem support_theta (q : ℕ) (hq : 5 ≤ q) :
    2*q ≤ sMin q ∧ sMin q ≤ 18*q := by
  obtain ⟨_,hl,hu⟩ := support_interval hq
  omega

end GQ.CriticalSupport

namespace HexMin
/-- Two-magnitude realization in the paper's rational circuit convention. -/
theorem paper_pair {a b q : ℕ} (ha : 0 < a) (hab : a ≤ b) (hq : a+b ≤ q) :
    ∃ g : Arr 3 q, IsCircuitQ g ∧ Primitive g ∧
      GQ.Profile (↑(a / Nat.gcd a b)) (↑(b / Nat.gcd a b)) g ∧
      ∀ x, g x ≠ 0 → (g x).natAbs = a / Nat.gcd a b ∨ (g x).natAbs = b / Nat.gcd a b := by
  obtain ⟨g,hg⟩ := two_magnitudes ha hab hq
  exact ⟨g,(isCircuit_iff_rat g).mp hg.1,hg.2.1,profile_of_pair hg,hg.2.2.2.2⟩
end HexMin
#print axioms HexMin.paper_pair
#print axioms GQ.CriticalSupport.support_interval
#print axioms GQ.CriticalSupport.support_theta

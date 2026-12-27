import Advance
import Second
import Pad
import SmallPairs
import Base14
import Base15
import Base23
import Base24

/-! Theorem 1B of 2612.05144v3. The gcd reduction is done before
selecting the base, so the construction only needs coprime inputs. -/
namespace HexMin

theorem Start.plus {r s} (H : Start r s) (k : Nat) : Start r (s + 2*k) := by
  induction k with
  | zero => simpa using H
  | succ k ih => rw [show s + 2*(k+1) = s + 2*k + 2 by omega]; exact ih.step

theorem Both.plus {r s} (H : Both r s) (k : Nat) : Both (r+k) (s+k) := by
  induction k with
  | zero => exact H
  | succ k ih => exact ih.step

theorem largePair {r s : Nat} (hr : 0 < r) (hs : r < s) (he : r = 1 → 4 ≤ s) :
    Start r s := by
  by_cases h : r = 1
  · have := he h
    subst r
    by_cases hp : s%2=0
    · rw [show s=4+2*((s-4)/2) by omega]; exact Base14.seed.plus _
    · rw [show s=5+2*((s-5)/2) by omega]; exact Base15.seed.plus _
  have hr' : 2 ≤ r := by omega
  by_cases hp : (s-r)%2=1
  · have hh := ((Base23.seed.plus (r-2)).start).plus ((s-r-1)/2)
    rwa [show 2+(r-2) = r by omega,show 3+(r-2)+2*((s-r-1)/2) = s by omega] at hh
  · have hh := ((Base24.seed.plus (r-2)).start).plus ((s-r-2)/2)
    rwa [show 2+(r-2) = r by omega,show 4+(r-2)+2*((s-r-2)/2) = s by omega] at hh

theorem reduced_pair {r s q : Nat} (hr : 0 < r) (hs : r ≤ s)
    (hc : Nat.Coprime r s) (hq : r+s ≤ q) :
    ∃ g : Arr 3 q, ExactPair g r s := by
  by_cases he : r = s
  · subst s
    have hh := hc.gcd_eq_one
    rw [Nat.gcd_self] at hh; subst r
    exact ⟨_,padPair (by decide) hq Small2.witness⟩
  by_cases hx : r = 1 ∧ s < 4
  · obtain ⟨rfl,hx⟩ := hx
    rcases (show s = 2 ∨ s = 3 by omega) with rfl|rfl
    · exact ⟨_,padPair (by decide) hq Small3.witness⟩
    · exact ⟨_,padPair (by decide) hq Small4.witness⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,G,_⟩ := largePair hr (by omega : r < s) (by omega)
  obtain ⟨g,hg,_⟩ := G.result hr hs hc hq
  exact ⟨g,hg⟩

/-- Theorem 1B, also including the binary cube at q = 2. -/
theorem two_magnitudes {a b q : Nat} (ha : 0 < a) (hab : a ≤ b) (hq : a+b ≤ q) :
    ∃ g : Arr 3 q, ExactPair g (a / Nat.gcd a b) (b / Nat.gcd a b) := by
  have h := Nat.gcd_pos_of_pos_left b ha
  exact reduced_pair (Nat.div_gcd_pos_of_pos_left b ha) (Nat.div_le_div_right hab)
    (Nat.coprime_div_gcd_div_gcd h) (Nat.le_trans (Nat.add_le_add (Nat.div_le_self _ _)
      (Nat.div_le_self _ _)) hq)

end HexMin
#print HexMin.ExactPair
#print axioms HexMin.reduced_pair
#print axioms HexMin.two_magnitudes

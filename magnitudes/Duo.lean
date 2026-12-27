import HexMin.Main

/-! General two-parameter version of the critical family. -/
namespace HexMin
set_option maxRecDepth 40000
set_option maxHeartbeats 2200000
structure Duo (n r s : Nat) (g1 g2 : Fn) (a b c a' b' c' : Nat) : Prop where
  bd1 : ∀ x y z, g1 x y z ≠ 0 → x < n ∧ y < n ∧ z < n
  bd2 : ∀ x y z, g2 x y z ≠ 0 → x < n ∧ y < n ∧ z < n
  v1 : ∀ x y z, g1 x y z = 0 ∨ g1 x y z = 1 ∨ g1 x y z = -1
  v2 : ∀ x y z, g2 x y z = 0 ∨ g2 x y z = 1 ∨ g2 x y z = -1
  dj : ∀ x y z, g1 x y z = 0 ∨ g2 x y z = 0
  s1 : LineSums n r g1
  s2 : LineSums n (-(s:Int)) g2
  t1 : g1 a b c = -1 ∨ g1 a b c = 1
  t2 : g2 a' b' c' = 1
  rigid : ∀ h : Fn, (∀ x y z, h x y z ≠ 0 → g1 x y z ≠ 0 ∨ g2 x y z ≠ 0) →
    (∀ y z, ¬ spX y z → sumN n (fun x => h x y z) = 0) →
    (∀ x z, ¬ spY x z → sumN n (fun y => h x y z) = 0) →
    (∀ x y, ¬ spZ x y → sumN n (fun z => h x y z) = 0) →
    h a b c = 0 → h a' b' c' = 0 → ∀ x y z, h x y z = 0


structure Advance (n r s : Nat) (g1 g2 : Fn) (a b c a' b' c' : Nat) : Prop
    extends Duo n r s g1 g2 a b c a' b' c' where
  ma : 2 ≤ a ∧ a < n ∧ 2 ≤ b ∧ b < n ∧ 2 ≤ c ∧ c < n
  ma' : 2 ≤ a' ∧ a' < n ∧ 2 ≤ b' ∧ b' < n ∧ 2 ≤ c' ∧ c' < n
  mne : a ≠ a' ∧ b ≠ b' ∧ c ≠ c'
  sign : g1 a b c = -1

def Extra (n : Nat) (g2 : Fn) (a' b' c' i j k : Nat) :=
  CodeOk i a' n ∧ CodeOk j b' n ∧ CodeOk k c' n ∧ g2 i j k = 1

def Start (r s : Nat) := ∃ g1 g2 a b c a' b' c' i j k,
  Duo (r+s) r s g1 g2 a b c a' b' c' ∧ Extra (r+s) g2 a' b' c' i j k

def Both (r s : Nat) := ∃ g1 g2 a b c a' b' c' i j k,
  Advance (r+s) r s g1 g2 a b c a' b' c' ∧ Extra (r+s) g2 a' b' c' i j k

theorem Both.start {r s} (h : Both r s) : Start r s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,G,e⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,G.toDuo,e⟩

end HexMin

/-
HEXAGON-HIA-EXTENSION-001 : definitions (Lean 4 core only, no Mathlib).

`Arr D q`      integer arrays on [q]^D
`InKer g`      every axis-line sum of g is zero (kernel of A_{q,D})
`IsCircuit g`  nonzero kernel array with inclusion-minimal support among nonzero kernel arrays
`HasMax/HasMin` H(g), m(g)
`Critical g`   g is a circuit with H(g)/m(g) = rho_q  (written H * den = num * m)
-/
namespace HexMin

abbrev Pt (D q : Nat) := Fin D → Fin q
abbrev Arr (D q : Nat) := Pt D q → Int

/-- change the `i`-th coordinate of `x` to `v` -/
def upd {D q : Nat} (x : Pt D q) (i : Fin D) (v : Fin q) : Pt D q := fun j => if j = i then v else x j

/-- sum of `g` along the axis line through `x` in direction `i` -/
def lineSum {D q : Nat} (g : Arr D q) (i : Fin D) (x : Pt D q) : Int :=
  ((List.finRange q).map fun v => g (upd x i v)).sum

def InKer {D q : Nat} (g : Arr D q) : Prop := ∀ i x, lineSum g i x = 0

def IsCircuit {D q : Nat} (g : Arr D q) : Prop :=
  InKer g ∧ (∃ x, g x ≠ 0) ∧
  ∀ h : Arr D q, InKer h → (∃ x, h x ≠ 0) → (∀ x, h x ≠ 0 → g x ≠ 0) → ∀ x, g x ≠ 0 → h x ≠ 0

def HasMax {D q : Nat} (g : Arr D q) (H : Nat) : Prop :=
  (∃ x, g x ≠ 0 ∧ (g x).natAbs = H) ∧ ∀ x, (g x).natAbs ≤ H

def HasMin {D q : Nat} (g : Arr D q) (m : Nat) : Prop :=
  (∃ x, g x ≠ 0 ∧ (g x).natAbs = m) ∧ ∀ x, g x ≠ 0 → m ≤ (g x).natAbs

/-- gcd of the entries is one -/
def Primitive {D q : Nat} (g : Arr D q) : Prop := ∀ d : Nat, (∀ x, (d : Int) ∣ g x) → d = 1

/-- rho_3 = 3/1 and rho_q = (r+1)/r with r = (q-1)/2 for q ≥ 4 -/
def rhoNum (q : Nat) : Nat := if q = 3 then 3 else (q - 1) / 2 + 1
def rhoDen (q : Nat) : Nat := if q = 3 then 1 else (q - 1) / 2

def Critical {D q : Nat} (g : Arr D q) : Prop :=
  IsCircuit g ∧ ∃ H m, HasMax g H ∧ HasMin g m ∧ H * rhoDen q = rhoNum q * m

/-- the claimed minimal dimension -/
def dmin (q : Nat) : Nat := if q = 3 then 4 else 3

end HexMin

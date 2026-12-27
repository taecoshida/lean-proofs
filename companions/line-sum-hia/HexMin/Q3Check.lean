import HexMin.Sums
import HexMin.Q3Data
/-! Finite checks for [3]^3 (evaluated by the Lean kernel, no native_decide).
    Every nonzero kernel array on [3]^3 contains, in its support, one of the 795 listed circuits, whose entries are ≤ 2 in
    absolute value.  Hence H ≤ 2m for every circuit of A_{3,3} and the ratio 3 is not attained. -/
namespace HexMin

def two (t : Nat) : Bool := t == 0 || (t &&& (t - 1)) != 0      -- a mask with 0 or ≥ 2 bits

def mask9 (b : Nat → Bool) : Nat :=
  (b 0).toNat + 2 * (b 1).toNat + 4 * (b 2).toNat + 8 * (b 3).toNat + 16 * (b 4).toNat + 32 * (b 5).toNat +
  64 * (b 6).toNat + 128 * (b 7).toNat + 256 * (b 8).toNat

theorem mask9_testBit_aux : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool, ∀ i, i < 9 →
    (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat +
      64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat).testBit i = [b0,b1,b2,b3,b4,b5,b6,b7,b8].getD i false := by
  decide +kernel

theorem mask9_testBit (b : Nat → Bool) (i) (hi : i < 9) : (mask9 b).testBit i = b i := by
  unfold mask9; rw [mask9_testBit_aux _ _ _ _ _ _ _ _ _ i hi]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

theorem mask9_lt (b : Nat → Bool) : mask9 b < 512 := by
  unfold mask9
  have h := fun i => Bool.toNat_le (b i)
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6; have := h 7; have := h 8
  omega

/-- not exactly one of three -/
def n1 (a b c : Bool) : Bool := !((a && !b && !c) || (!a && b && !c) || (!a && !b && c))

theorem mask9_mem_aux : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
    (n1 b0 b1 b2 && n1 b3 b4 b5 && n1 b6 b7 b8 && n1 b0 b3 b6 && n1 b1 b4 b7 && n1 b2 b5 b8) = true →
    layerMasks.contains (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat +
      64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat) = true := by
  decide +kernel

/-- exactly-one positions over the three layers -/
def ones (a b c : Nat) : Nat := (a ^^^ b ^^^ c) ^^^ (a &&& b &&& c)

def covered (a b c : Nat) : Bool :=
  (circ27.any fun t => (t.1 &&& a) == t.1 && (t.2.1 &&& b) == t.2.1 && (t.2.2.1 &&& c) == t.2.2.1) ||
  (oddChains.any fun t => t.1 == a && t.2.1 == b && t.2.2.1 == c)

/-- the main finite computation: 50^3 triples of layer masks -/
theorem cover_check : (layerMasks.all fun a => layerMasks.all fun b => layerMasks.all fun c =>
    ones a b c != 0 || (a + b + c) == 0 || covered a b c) = true := by decide +kernel

/-! lines of [3]^3 on indices 9 i + 3 j + k -/
def lines27 : List (Nat × Nat × Nat) :=
  (List.range 3).flatMap fun a => (List.range 3).flatMap fun b =>
    [(3*a+b, 9+3*a+b, 18+3*a+b), (9*a+b, 9*a+3+b, 9*a+6+b), (9*a+3*b, 9*a+3*b+1, 9*a+3*b+2)]

def bitOf (a b c i : Nat) : Bool :=
  if i < 9 then a.testBit i else if i < 18 then b.testBit (i-9) else c.testBit (i-18)

/-- table check for the 795 arrays: masks describe the support, all line sums vanish, |entries| ≤ 2, nonzero -/
theorem circ27_check : (circ27.all fun t =>
    ((List.range 27).all fun i => (t.2.2.2.getD i 0 != 0) == bitOf t.1 t.2.1 t.2.2.1 i && decide ((t.2.2.2.getD i 0).natAbs ≤ 2)) &&
    (lines27.all fun l => decide (t.2.2.2.getD l.1 0 + t.2.2.2.getD l.2.1 0 + t.2.2.2.getD l.2.2 0 = 0)) &&
    ((List.range 27).any fun i => t.2.2.2.getD i 0 != 0)) = true := by decide +kernel

/-- consecutive chain points are the only two points of some line inside the support -/
def linkOk (a b c p r : Nat) : Bool :=
  lines27.any fun l =>
    let s := [l.1, l.2.1, l.2.2]
    s.contains p && s.contains r && p != r && s.all fun x => x == p || x == r || !(bitOf a b c x)

def chainOk (a b c : Nat) : List Nat → Bool
  | p :: r :: rest => linkOk a b c p r && chainOk a b c (r :: rest)
  | _ => true

theorem odd_check : (oddChains.all fun t => chainOk t.1 t.2.1 t.2.2.1 t.2.2.2 && t.2.2.2.length % 2 == 0 && decide (0 < t.2.2.2.length) &&
    t.2.2.2.head? == t.2.2.2.getLast? && bitOf t.1 t.2.1 t.2.2.1 (t.2.2.2.headD 0) && decide (t.2.2.2.headD 0 < 27)) = true := by decide +kernel

end HexMin

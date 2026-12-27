import EightMatrix
/-! The integral identities are checked against the oriented triangle columns. -/
namespace EightDeck
noncomputable section
open OB
set_option maxHeartbeats 18000000
set_option maxRecDepth 26000

namespace Case1
theorem inv_ok : left * right = 1 := by
  have h : ∀ i j : T, (left * right) i j == (1 : Matrix T T ℤ) i j := by decide +kernel
  exact Matrix.ext (fun i j => eq_of_beq (h i j))

theorem col_ok : left * table X = update change := by
  have h : ∀ i j : T, (left * table X) i j == update change i j := by decide +kernel
  exact Matrix.ext (fun i j => eq_of_beq (h i j))

def F := cut X 1 left right change inv_ok col_ok (by decide +kernel)
theorem visible : F.Readable :=
  readable _ _ _ _ _ _ _ _ (Or.inl rfl)
end Case1

namespace Case2
theorem inv_ok : left * right = 1 := by
  have h : ∀ i j : T, (left * right) i j == (1 : Matrix T T ℤ) i j := by decide +kernel
  exact Matrix.ext (fun i j => eq_of_beq (h i j))

theorem col_ok : left * table X = update change := by
  have h : ∀ i j : T, (left * table X) i j == update change i j := by decide +kernel
  exact Matrix.ext (fun i j => eq_of_beq (h i j))

def F := cut X 2 left right change inv_ok col_ok (by decide +kernel)
theorem visible : F.Readable :=
  readable _ _ _ _ _ _ _ _ (Or.inr (by decide +kernel))
end Case2

namespace Case3
theorem inv_ok : left * right = 1 := by
  have h : ∀ i j : T, (left * right) i j == (1 : Matrix T T ℤ) i j := by decide +kernel
  exact Matrix.ext (fun i j => eq_of_beq (h i j))

theorem col_ok : left * table X = update change := by
  have h : ∀ i j : T, (left * table X) i j == update change i j := by decide +kernel
  exact Matrix.ext (fun i j => eq_of_beq (h i j))

def F := cut X 3 left right change inv_ok col_ok (by decide +kernel)
theorem visible : F.Readable :=
  readable _ _ _ _ _ _ _ _ (Or.inr (by decide +kernel))
end Case3

namespace Case4
theorem inv_ok : left * right = 1 := by
  have h : ∀ i j : T, (left * right) i j == (1 : Matrix T T ℤ) i j := by decide +kernel
  exact Matrix.ext (fun i j => eq_of_beq (h i j))

theorem col_ok : left * table X = update change := by
  have h : ∀ i j : T, (left * table X) i j == update change i j := by decide +kernel
  exact Matrix.ext (fun i j => eq_of_beq (h i j))

def F := cut X 4 left right change inv_ok col_ok (by decide +kernel)
theorem visible : F.Readable :=
  readable _ _ _ _ _ _ _ _ (Or.inr (by decide +kernel))
end Case4


end
end EightDeck
#print axioms EightDeck.Case1.visible
#print axioms EightDeck.Case2.visible
#print axioms EightDeck.Case3.visible
#print axioms EightDeck.Case4.visible

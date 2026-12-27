import NineMatrix
/-! The integral identities are checked against the oriented triangle columns. -/
namespace NineDeck
noncomputable section
open OB
set_option maxHeartbeats 52000000
set_option maxRecDepth 52000

namespace Case1
theorem inv_ok : left * right = 1 := by
  have h : ∀ i j : T, (left * right) i j == (1 : Matrix T T ℤ) i j := by decide +kernel
  exact Matrix.ext (fun i j => eq_of_beq (h i j))

theorem col_ok : left * table X = update change := by
  have h : ∀ i j : T, (left * table X) i j == update change i j := by decide +kernel
  exact Matrix.ext (fun i j => eq_of_beq (h i j))

def F := cut X 4 left right change inv_ok col_ok (by decide +kernel)
theorem visible : F.Readable :=
  readable _ _ _ _ _ _ _ _ (Or.inr (by decide +kernel))
end Case1

def twice (v w : T → ℤ) : Matrix T T ℤ :=
  update v + Matrix.of (fun i j => if j = 1 then w i else 0)

namespace Case2
theorem inv_ok : left * right = 1 := by
  have h : ∀ i j : T, (left * right) i j == (1 : Matrix T T ℤ) i j := by decide +kernel
  exact Matrix.ext (fun i j => eq_of_beq (h i j))

theorem col_ok : left * table X = twice change second := by
  have h : ∀ i j : T, (left * table X) i j == twice change second i j := by decide +kernel
  exact Matrix.ext (fun i j => eq_of_beq (h i j))

theorem cover : ∀ u : V, (∃ t : T, u ∈ X.tri t ∧ change t = 0 ∧ second t = 1) ∧
    (∃ t : T, u ∈ X.tri t ∧ change t = 1 ∧ second t = 1) := by decide +kernel

end Case2
end
end NineDeck
#print axioms NineDeck.Case1.visible
#print axioms NineDeck.Case2.inv_ok
#print axioms NineDeck.Case2.col_ok
#print axioms NineDeck.Case2.cover

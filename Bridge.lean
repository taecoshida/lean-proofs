module
public import TheoremT
public import Recurrence
@[expose] public section

open VertexCounting Interference
namespace Short
-- Any common homotopy invariant reading the absolute order suffices.
theorem count {n N : ℕ} (a : System) (y : ℕ → ℤ)
    (X : (Fin N → Bool) → OnVertices n)
    (x : (Fin N → Bool) → ℕ → ℤ)
    (run : ∀ w, Run a N y (x w) (fun j => if hj : j < N then w ⟨j,hj⟩ else false))
    (readout : ∀ v w, ht (X v) = ht (X w) → (x v N).natAbs = (x w N).natAbs) :
    2^N ≤ h n := by
  have inj : Function.Injective (fun w => ht (X w)) := by
    intro v w eq
    have same := inject (run v) (run w) (readout v w eq)
    funext j
    simpa using same j.val j.isLt
  have mono : Set.range (fun w => ht (X w)) ⊆ Set.range (ht (n := n)) := by
    rintro _ ⟨w,rfl⟩
    exact ⟨X w,rfl⟩
  have le := Set.ncard_le_ncard mono (Set.finite_range _)
  rw [Set.ncard_range_of_injective inj] at le
  simpa [h, Nat.card_eq_fintype_card, Fintype.card_fun] using le
#print axioms count
end Short

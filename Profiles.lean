module
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Tactic
@[expose] public section


/-!
2612.08098v1. Layer profiles are natural-number arrays indexed by a prime
and a layer. This treats the profile part of the optimal exchange theorem,
including the extremal-path argument. It does not construct the simplicial trees.
-/

namespace FaceExchange
noncomputable section
variable {I P : Type*} [Nonempty I]

def Profile (u : P → ℕ → ℕ) : Prop :=
  (∀ p, Antitone (u p)) ∧ {z : P × ℕ | u z.1 z.2 ≠ 0}.Finite

def admissible (u : I → P → ℕ → ℕ) (k : ℕ) (t : P → ℕ → ℕ) : Prop :=
  ∀ i p a, t p a ≤ u i p a ∧ u i p a ≤ t p a + k

def diameterLE (u : I → P → ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ i j p a, u i p a ≤ u j p a + k

theorem common_iff (u : I → P → ℕ → ℕ) (hu : ∀ i, Profile (u i)) (k : ℕ) :
    (∃ t, Profile t ∧ admissible u k t) ↔ diameterLE u k := by
  classical
  constructor
  · rintro ⟨t, _, ht⟩ i j p a
    exact (ht i p a).2.trans (Nat.add_le_add_right (ht j p a).1 k)
  · intro h
    let i₀ : I := Classical.arbitrary I
    have e (p : P) (a : ℕ) : ∃ v, ∃ i, u i p a = v := ⟨_, i₀, rfl⟩
    let t := fun p a => Nat.find (e p a)
    have ht (p : P) (a : ℕ) : ∃ i, u i p a = t p a := Nat.find_spec (e p a)
    have hl (i : I) (p : P) (a : ℕ) : t p a ≤ u i p a :=
      Nat.find_min' (e p a) ⟨i, rfl⟩
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · intro p a b hab
      obtain ⟨i, hi⟩ := ht p a
      exact (hl i p b).trans (((hu i).1 p hab).trans_eq hi)
    · apply (hu i₀).2.subset
      intro z hz
      change t z.1 z.2 ≠ 0 at hz
      change u i₀ z.1 z.2 ≠ 0
      exact (lt_of_lt_of_le (Nat.pos_of_ne_zero hz) (hl i₀ _ _)).ne'
    · intro i p a
      obtain ⟨j, hj⟩ := ht p a
      exact ⟨hl i p a, by rw [← hj]; exact h i j p a⟩

/-- The interlacing test at every layer, with h a positive slot number. -/
theorem interlace (t g k : ℕ) :
    (t ≤ g ∧ g ≤ t + k) ↔
    ∀ h : ℕ, 1 ≤ h → (h + k ≤ g → h ≤ t) ∧ (h ≤ t → h ≤ g) := by
  constructor
  · intro _ h _
    omega
  · intro h
    have ha := h (t+1) (by omega)
    by_cases ht : t = 0
    · omega
    have hb := h t (by omega)
    omega

/-- On a path of length d, each coordinate changes by at most one per move.
If the endpoint distance is d, a single extremal layer certifies every subpath. -/
def stepBound (u : ℕ → P → ℕ) (d : ℕ) : Prop :=
  ∀ i, i < d → ∀ p, u (i+1) p ≤ u i p + 1 ∧ u i p ≤ u (i+1) p + 1

theorem pathBound {u : ℕ → P → ℕ} {d : ℕ} (h : stepBound u d) {i j : ℕ}
    (ij : i ≤ j) (jd : j ≤ d) (p : P) :
    u j p ≤ u i p + (j-i) ∧ u i p ≤ u j p + (j-i) := by
  induction j, ij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hs := h j (by omega) p
    have hi := ih (by omega)
    omega

theorem geodesic {u : ℕ → P → ℕ} {d : ℕ} (h : stepBound u d)
    (ends : ∃ p, u d p = u 0 p + d ∨ u 0 p = u d p + d) :
    ∃ p, ∀ i j, i ≤ j → j ≤ d →
      (u j p = u i p + (j-i) ∨ u i p = u j p + (j-i)) ∧
      ∀ q, u j q ≤ u i q + (j-i) ∧ u i q ≤ u j q + (j-i) := by
  obtain ⟨p, hp⟩ := ends
  refine ⟨p, fun i j hij hjd => ⟨?_, pathBound h hij hjd⟩⟩
  have h₀ := pathBound h (Nat.zero_le i) (by omega) p
  have h₁ := pathBound h hij hjd p
  have h₂ := pathBound h hjd le_rfl p
  omega

end
end FaceExchange
#print axioms FaceExchange.common_iff
#print axioms FaceExchange.interlace
#print axioms FaceExchange.geodesic

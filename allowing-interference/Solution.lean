module

public import HomotopyTypes.Homology

@[expose] public section

/-!
# Proofs of the statements in `Challenge.lean`

The definitions repeat those of `Challenge.lean` verbatim. They unfold to the definitions of the
development in `HomotopyTypes/`.
-/

open Finset

namespace SimplicialRealization

variable {V : Type} [LinearOrder V] [Fintype V]

/-- A simplicial complex: a family of finite sets closed under passing to subsets. (The empty set is
allowed as a member. It is the face of dimension `-1`.) -/
def IsComplex (T : Set (Finset V)) : Prop := ∀ G ∈ T, ∀ G', G' ⊆ G → G' ∈ T

/-- The incidence sign `(-1) ^ i`, where `i` is the number of elements of `G` smaller than `v`. For
`v ∉ G`, this is the sign of the face `G` in the boundary of the oriented simplex `G ∪ {v}`. -/
def incidence (v : V) (G : Finset V) : ℤ := (-1) ^ (G.filter (· < v)).card

/-- The simplicial boundary map. A chain is an integer function on finite sets of vertices. The
coefficient of `∂ f` at `G` is the sum of `± f (G ∪ {v})` over all vertices `v ∉ G`. -/
def boundary : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ) where
  toFun f G := ∑ v ∈ Gᶜ, incidence v G * f (insert v G)
  map_add' f g := by ext G; simp [mul_add, sum_add_distrib]
  map_smul' c f := by
    ext G
    simp only [Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The chains of `T` on faces with `k` vertices, that is, of dimension `k - 1`. -/
def chains (T : Set (Finset V)) (k : ℕ) : Submodule ℤ (Finset V → ℤ) where
  carrier := {f | ∀ G, f G ≠ 0 → G ∈ T ∧ G.card = k}
  zero_mem' := fun _ h => absurd rfl h
  add_mem' := fun {f g} hf hg G h => by
    by_cases h0 : f G = 0
    · exact hg G (by simpa [h0] using h)
    · exact hf G h0
  smul_mem' := fun c f hf G h => hf G fun h0 => h (by simp [h0])

/-- The cycles of `T` on faces with `k` vertices. -/
def cycles (T : Set (Finset V)) (k : ℕ) : Submodule ℤ (Finset V → ℤ) :=
  chains T k ⊓ LinearMap.ker boundary

/-- The reduced integral homology group of `T` in degree `k - 1`: the cycles on faces with `k`
vertices, modulo the boundaries of the chains on faces with `k + 1` vertices. The empty face is
included, so `k = 0` gives degree `-1`. -/
abbrev ReducedHomology (T : Set (Finset V)) (k : ℕ) : Type :=
  cycles T k ⧸ ((chains T (k + 1)).map boundary).comap (cycles T k).subtype
end SimplicialRealization

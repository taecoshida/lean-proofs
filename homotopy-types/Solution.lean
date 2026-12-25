module

public import HomotopyTypes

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

/-- `T` is a complex on `n` vertices that contains all sets of at most `⌊n/2⌋ + 1` vertices and no
set of more than `⌊n/2⌋ + 2` vertices. Its reduced homology in degree `⌊n/2⌋` is the direct sum of
the groups `ℤ/mᵢ`, and all its other reduced homology groups vanish. -/
def Realizes {n r : ℕ} (T : Set (Finset (Fin n))) (m : Fin r → ℕ) : Prop :=
  IsComplex T ∧ (∀ G, G.card ≤ n / 2 + 1 → G ∈ T) ∧ (∀ G ∈ T, G.card ≤ n / 2 + 2) ∧
    Nonempty (ReducedHomology T (n / 2 + 1) ≃+ ∀ i, ZMod (m i)) ∧
    ∀ k, k ≠ n / 2 + 1 → Subsingleton (ReducedHomology T k)

/-- **Realization theorem.** Let `n ≥ 27`, and let `m₁, …, mᵣ ≥ 2` be integers with
`∑ ⌈log₂ mᵢ⌉ ≤ C(n - 14, ⌊n/2⌋ - 1)`. Then some complex on `n` vertices with full
`⌊n/2⌋`-skeleton has `ℤ/m₁ ⊕ ⋯ ⊕ ℤ/mᵣ` as its only nonzero reduced homology group, in degree
`⌊n/2⌋`. No divisibility among the `mᵢ` is assumed, and `r = 0` is allowed. -/
theorem realization {n : ℕ} (hn : 27 ≤ n) {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, 2 ≤ m i)
    (hcap : ∑ i, Nat.clog 2 (m i) ≤ (n - 14).choose (n / 2 - 1)) :
    ∃ T : Set (Finset (Fin n)), Realizes T m :=
  HomotopyTypes.realize hn m hm hcap

/-- The realization theorem under the hypotheses of version 1 of the source paper (Theorem 1.2 there,
parts (i) and (ii) and the statement on the skeleton): `n ≥ 103`, and the total number of binary digits of
`m₁, …, mᵣ` is at most `C(n - 74, ⌊n/2⌋ - 23)`. -/
theorem realization_of_source {n : ℕ} (hn : 103 ≤ n) {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, 2 ≤ m i)
    (hcap : ∑ i, (Nat.log 2 (m i) + 1) ≤ (n - 74).choose (n / 2 - 23)) :
    ∃ T : Set (Finset (Fin n)), Realizes T m := by
  refine realization (by omega) m hm ?_
  have h1 : ∑ i, Nat.clog 2 (m i) ≤ ∑ i, (Nat.log 2 (m i) + 1) :=
    sum_le_sum fun i _ => Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have h2 : ∀ a b j : ℕ, a.choose b ≤ (a + j).choose (b + j) := by
    intro a b j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      refine ih.trans ?_
      rw [← add_assoc, ← add_assoc, Nat.choose_succ_succ']
      exact Nat.le_add_right _ _
  have h3 := h2 (n - 74) (n / 2 - 23) 22
  have h4 : (n - 74 + 22).choose (n / 2 - 23 + 22) ≤ (n - 14).choose (n / 2 - 1) := by
    rw [show n / 2 - 23 + 22 = n / 2 - 1 by omega]
    exact Nat.choose_le_choose _ (by omega)
  omega

/-- **Counting.** For `n ≥ 27`, the finite reduced homology groups in degree `⌊n/2⌋` of complexes
that use all `n` vertices have at least `2 ^ C(n - 14, ⌊n/2⌋ - 1)` different orders. -/
theorem many_homology_groups {n : ℕ} (hn : 27 ≤ n) :
    2 ^ (n - 14).choose (n / 2 - 1) ≤
      {a : ℕ | ∃ T : Set (Finset (Fin n)), IsComplex T ∧ (∀ v, {v} ∈ T) ∧
        Finite (ReducedHomology T (n / 2 + 1)) ∧
        Nat.card (ReducedHomology T (n / 2 + 1)) = a}.ncard := by
  have hsub : ((Icc 1 (2 ^ (n - 14).choose (n / 2 - 1)) : Finset ℕ) : Set ℕ) ⊆
      {a : ℕ | ∃ T : Set (Finset (Fin n)), IsComplex T ∧ (∀ v, {v} ∈ T) ∧
        Finite (ReducedHomology T (n / 2 + 1)) ∧
        Nat.card (ReducedHomology T (n / 2 + 1)) = a} := by
    intro a ha
    rw [mem_coe, mem_Icc] at ha
    have key : ∃ (r : ℕ) (m : Fin r → ℕ), (∀ i, 2 ≤ m i) ∧
        ∑ i, Nat.clog 2 (m i) ≤ (n - 14).choose (n / 2 - 1) ∧ ∏ i, m i = a := by
      rcases Nat.eq_or_lt_of_le ha.1 with rfl | h
      · exact ⟨0, fun _ => 2, fun _ => le_rfl, by simp, by simp⟩
      · refine ⟨1, fun _ => a, fun _ => h, ?_, by simp⟩
        simpa using Nat.clog_le_of_le_pow ha.2
    obtain ⟨r, m, h1, h2, h3⟩ := key
    obtain ⟨T, t1, t2, -, ⟨e⟩, -⟩ := realization hn m h1 h2
    have : ∀ i, NeZero (m i) := fun i => ⟨by have := h1 i; omega⟩
    refine ⟨T, t1, fun v => t2 _ (by simp), Finite.of_equiv _ e.symm.toEquiv, ?_⟩
    rw [Nat.card_congr e.toEquiv, Nat.card_pi, ← h3]
    exact prod_congr rfl fun i _ => Nat.card_zmod _
  have hfin : {a : ℕ | ∃ T : Set (Finset (Fin n)), IsComplex T ∧ (∀ v, {v} ∈ T) ∧
        Finite (ReducedHomology T (n / 2 + 1)) ∧
        Nat.card (ReducedHomology T (n / 2 + 1)) = a}.Finite := by
    refine (Set.finite_range fun T : Set (Finset (Fin n)) =>
      Nat.card (ReducedHomology T (n / 2 + 1))).subset ?_
    rintro a ⟨T, -, -, -, h⟩
    exact ⟨T, h⟩
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, Nat.card_Icc] at this
  omega

/-- **Realization theorem in all dimensions.** Let `d ≥ 3` and `n ≥ d + 13`, and let
`m₁, …, mᵣ ≥ 2` be integers with `∑ ⌈log₂ mᵢ⌉ ≤ C(n - 14, d - 2) + C(n - 15, d - 3) - 2`. Then some
complex on `n` vertices contains all sets of at most `d` vertices and no set of more than `d + 1`
vertices, and `ℤ/m₁ ⊕ ⋯ ⊕ ℤ/mᵣ` is its only nonzero reduced homology group, in degree `d - 1`. The
number `2` is written on the left of the hypothesis to avoid truncated subtraction. -/
theorem realization_all_dimensions {n d : ℕ} (hd : 3 ≤ d) (hn : d + 13 ≤ n) {r : ℕ}
    (m : Fin r → ℕ) (hm : ∀ i, 2 ≤ m i)
    (hcap : ∑ i, Nat.clog 2 (m i) + 2 ≤ (n - 14).choose (d - 2) + (n - 15).choose (d - 3)) :
    ∃ T : Set (Finset (Fin n)), IsComplex T ∧ (∀ G, G.card ≤ d → G ∈ T) ∧
      (∀ G ∈ T, G.card ≤ d + 1) ∧
      Nonempty (ReducedHomology T d ≃+ ∀ i, ZMod (m i)) ∧
      ∀ k, k ≠ d → Subsingleton (ReducedHomology T k) :=
  HomotopyTypes.realize_general hd hn m hm hcap

/-- **Realization theorem with many blocks of auxiliary vertices.** Let `d ≥ 3` and `s ≥ d`, let
`p ≥ 13` be a prime, and let `K = C(s - 1, d - 2) + C(s - 2, d - 3) - 3 ≥ 1`. If
`∑ ⌈log₂ mᵢ⌉ ≤ K (p - 1) ^ 2`, then the conclusion of `realization_all_dimensions` holds for
complexes on `n = s + 12 p + 1` vertices. For fixed `d` this capacity has the order `n ^ d`. -/
theorem realization_many_blocks {s d p K : ℕ} (hd : 3 ≤ d) (hs : d ≤ s) (hp : p.Prime)
    (h13 : 13 ≤ p) (hK : K + 3 = (s - 1).choose (d - 2) + (s - 2).choose (d - 3)) (hK1 : 1 ≤ K)
    {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, 2 ≤ m i)
    (hcap : ∑ i, Nat.clog 2 (m i) ≤ K * (p - 1) ^ 2) :
    ∃ T : Set (Finset (Fin (s + 12 * p + 1))), IsComplex T ∧ (∀ G, G.card ≤ d → G ∈ T) ∧
      (∀ G ∈ T, G.card ≤ d + 1) ∧
      Nonempty (ReducedHomology T d ≃+ ∀ i, ZMod (m i)) ∧
      ∀ k, k ≠ d → Subsingleton (ReducedHomology T k) :=
  HomotopyTypes.Blocks.realize_blocks hd hs hp h13 m hm (by omega)
    (by rw [show (s - 1).choose (d - 2) + (s - 2).choose (d - 3) - 3 = K by omega, ← pow_two]
        exact hcap)

/-- **The case of dimension two.** Let `p ≥ 13` be a prime and `s ≥ 0`. If
`∑ ⌈log₂ mᵢ⌉ ≤ (p - 1) ^ 2`, then some complex on `s + 12 p + 1` vertices contains all edges and no
set of more than three vertices, and `ℤ/m₁ ⊕ ⋯ ⊕ ℤ/mᵣ` is its only nonzero reduced homology group, in
degree one. -/
theorem realization_dimension_two {s p : ℕ} (hp : p.Prime) (h13 : 13 ≤ p) {r : ℕ} (m : Fin r → ℕ)
    (hm : ∀ i, 2 ≤ m i) (hcap : ∑ i, Nat.clog 2 (m i) ≤ (p - 1) ^ 2) :
    ∃ T : Set (Finset (Fin (s + 12 * p + 1))), IsComplex T ∧ (∀ G, G.card ≤ 2 → G ∈ T) ∧
      (∀ G ∈ T, G.card ≤ 3) ∧
      Nonempty (ReducedHomology T 2 ≃+ ∀ i, ZMod (m i)) ∧
      ∀ k, k ≠ 2 → Subsingleton (ReducedHomology T k) :=
  HomotopyTypes.Blocks.realize_two hp h13 m hm (by rw [← pow_two]; exact hcap)

/-- **Fixed dimension.** For every `d ≥ 2` there is a constant `C` such that every nontrivial finite
abelian group `G` is the only nonzero reduced homology group, in degree `d - 1`, of a complex on
`n ≤ C (log |G|) ^ (1 / d)` vertices that contains all sets of at most `d` vertices and no set of
more than `d + 1` vertices. -/
theorem finite_abelian_groups_fixed_dimension {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G],
      ∃ n : ℕ, (n : ℝ) ≤ C * Real.log (Nat.card G) ^ (1 / (d : ℝ)) ∧
        ∃ T : Set (Finset (Fin n)), IsComplex T ∧ (∀ F, F.card ≤ d → F ∈ T) ∧
          (∀ F ∈ T, F.card ≤ d + 1) ∧
          Nonempty (ReducedHomology T d ≃+ G) ∧
          ∀ k, k ≠ d → Subsingleton (ReducedHomology T k) :=
  HomotopyTypes.Blocks.realize_group hd

end SimplicialRealization

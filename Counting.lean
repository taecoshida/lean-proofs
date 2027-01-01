module

public import Solution
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
Counting supplement to Hexagon 2612.07427v3, Theorem 1.1.
The concrete invariant here is the order of the middle reduced homology group.
A separate transfer lemma applies to any classifier preserving this invariant.
-/
open Finset Filter Topology
open SimplicialRealization

namespace VertexCounting

def capacity (n : ℕ) : ℕ :=
  (n - 14).choose (n / 2 - 1) + (n - 15).choose (n / 2 - 2) - 2

abbrev OnVertices (n : ℕ) :=
  {T : Set (Finset (Fin n)) // IsComplex T ∧ ∀ v, {v} ∈ T}

noncomputable def order {n : ℕ} (T : OnVertices n) : ℕ :=
  Nat.card (ReducedHomology T.val (n / 2 + 1))

theorem two_le_sum {n : ℕ} (hn : 27 ≤ n) :
    2 ≤ (n - 14).choose (n / 2 - 1) + (n - 15).choose (n / 2 - 2) :=
  by
    have h := Nat.choose_pos (show n / 2 - 1 ≤ n - 14 by omega)
    have h' := Nat.choose_pos (show n / 2 - 2 ≤ n - 15 by omega)
    omega

/-- Every positive order in the full interval in version 3 occurs. -/
theorem realize_order {n a : ℕ} (hn : 27 ≤ n) (ha : 1 ≤ a) (hb : a ≤ 2 ^ capacity n) :
    ∃ T : OnVertices n, order T = a := by
  have key : ∃ (r : ℕ) (m : Fin r → ℕ), (∀ i, 2 ≤ m i) ∧
      ∑ i, Nat.clog 2 (m i) ≤ capacity n ∧ ∏ i, m i = a := by
    rcases Nat.eq_or_lt_of_le ha with rfl | h
    · exact ⟨0, fun _ => 2, fun _ => le_rfl, by simp, by simp⟩
    · refine ⟨1, fun _ => a, fun _ => h, ?_, by simp⟩
      simpa using Nat.clog_le_of_le_pow hb
  obtain ⟨r, m, h1, h2, h3⟩ := key
  have hsum := two_le_sum hn
  unfold capacity at h2
  obtain ⟨T, t1, t2, -, ⟨e⟩, -⟩ :=
    realization_all_dimensions (n := n) (d := n / 2 + 1) (by omega) (by omega) m h1 (by rw [show n / 2 + 1 - 2 = n / 2 - 1 by omega, show n / 2 + 1 - 3 = n / 2 - 2 by omega]; omega)
  have : ∀ i, NeZero (m i) := fun i => ⟨by have := h1 i; omega⟩
  refine ⟨⟨T, t1, fun v => t2 _ (by simp)⟩, ?_⟩
  change Nat.card (ReducedHomology T (n / 2 + 1)) = a
  rw [Nat.card_congr e.toEquiv, Nat.card_pi, ← h3]
  exact prod_congr rfl fun i _ => Nat.card_zmod _

/-- The classifier may take values in an infinite type. Only its image is counted. -/
theorem count_lower {n : ℕ} (hn : 27 ≤ n) {α : Type*} (f : OnVertices n → α)
    (hf : ∀ X Y, f X = f Y → order X = order Y) :
    2 ^ capacity n ≤ (Set.range f).ncard := by
  classical
  have h : ∀ i : Fin (2 ^ capacity n), ∃ X : OnVertices n, order X = i.val + 1 :=
    fun i => realize_order hn (by omega) i.isLt
  choose g hg using h
  let inj : Fin (2 ^ capacity n) → Set.range f := fun i => ⟨f (g i), g i, rfl⟩
  have hi : Function.Injective inj := by
    intro i j hij
    have eq := hf (g i) (g j) (congrArg Subtype.val hij)
    rw [hg, hg] at eq
    exact Fin.ext (Nat.add_right_cancel eq)
  have H := Nat.card_le_card_of_injective inj hi
  simpa only [Nat.card_fin, Nat.card_coe_set_eq] using H

theorem order_lower {n : ℕ} (hn : 27 ≤ n) :
    2 ^ capacity n ≤ (Set.range (order (n := n))).ncard :=
  count_lower hn order (fun _ _ h => h)

noncomputable def bits (x : ℕ) : ℝ := Real.log x / Real.log 2

theorem bits_lower {n x : ℕ} (h : 2 ^ capacity n ≤ x) :
    (capacity n : ℝ) ≤ bits x := by
  have h' : (2 : ℝ) ^ capacity n ≤ (x : ℝ) := by exact_mod_cast h
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).2
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h'

end VertexCounting
#print axioms VertexCounting.realize_order
#print axioms VertexCounting.count_lower
#print axioms VertexCounting.order_lower
#print axioms VertexCounting.bits_lower

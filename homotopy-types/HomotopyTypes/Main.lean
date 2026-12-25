module

public import HomotopyTypes.Realization
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# The construction on `n` vertices
-/

open Finset

namespace HomotopyTypes

/-- The frame on `Fin (s + 13)`. -/
def finFrame (s : ℕ) : Frame (Fin (s + 12 + 1)) s where
  main i := ⟨i.1 + 1, by omega⟩
  aux x := ⟨s + 1 + x.rank, by have := x.rank_lt; omega⟩
  main_mono i j h := by simp only [Fin.lt_def] at *; omega
  aux_mono x y h := by
    have : x.rank < y.rank := h
    simp only [Fin.lt_def]; omega
  main_lt_aux i x := by simp only [Fin.lt_def]; omega
  bot_lt_main i := by
    rw [bot_lt_iff_ne_bot]; intro h
    have : i.1 + 1 = 0 := congrArg Fin.val h
    omega
  bot_lt_aux x := by
    rw [bot_lt_iff_ne_bot]; intro h
    have : s + 1 + x.rank = 0 := congrArg Fin.val h
    omega

/-- The first position of an interval. -/
def offset {r : ℕ} (l : Fin r → ℕ) (i : Fin r) : ℕ := ∑ j ∈ univ.filter (· < i), l j

theorem offset_add {r : ℕ} (l : Fin r → ℕ) (i : Fin r) :
    offset l i + l i = ∑ j ∈ univ.filter (· ≤ i), l j := by
  have : univ.filter (· ≤ i) = insert i (univ.filter (· < i)) := by
    ext j; simp [le_iff_eq_or_lt]
  rw [this, sum_insert (by simp), add_comm]; rfl

theorem offset_le {r : ℕ} (l : Fin r → ℕ) (i : Fin r) : offset l i + l i ≤ ∑ j, l j := by
  rw [offset_add]; exact sum_le_sum_of_subset (subset_univ _)

theorem offset_lt {r : ℕ} (l : Fin r → ℕ) {i i' : Fin r} (h : i < i') :
    offset l i + l i ≤ offset l i' := by
  rw [offset_add]
  exact sum_le_sum_of_subset fun j hj => by
    simp only [mem_filter, mem_univ, true_and] at *; exact lt_of_le_of_lt hj h

/-- The data of the construction for orders `m i` with `1 ≤ m i ≤ 2 ^ l i`. -/
theorem exists_setup {s k r : ℕ} {l m : Fin r → ℕ} (hl : ∀ i, 0 < l i) (hm : ∀ i, 1 ≤ m i)
    (hml : ∀ i, m i ≤ 2 ^ l i) (hs : 0 < s) (L : Layout s k (∑ i, l i)) :
    ∃ D : Setup (Fin (s + 12 + 1)) s k (∑ i, l i) (Fin r), D.m = m := by
  classical
  have hdig := fun i => exists_digits (l i) (m i) (by exact_mod_cast hm i) (by exact_mod_cast hml i)
  choose X x1 x2 x3 using hdig
  have hj : ∀ u, ∃ (V : Finset (Fin s)) (x y : Fin s), u + 1 < ∑ i, l i → x ∈ V ∧ y ∈ V ∧
      V.erase x = L.S u ∧ V.erase y = L.S (u + 1) ∧
      ∀ w ∈ V, ∀ v < ∑ i, l i, V.erase w = L.S v →
        L.col v = L.col (u + 1) ∨ L.col (v + 1) = L.col (u + 1) → v = u ∨ v = u + 1 := by
    intro u
    by_cases h : u + 1 < ∑ i, l i
    · obtain ⟨V, x, y, h'⟩ := L.join u h
      exact ⟨V, x, y, fun _ => h'⟩
    · exact ⟨∅, ⟨0, hs⟩, ⟨0, hs⟩, fun h' => absurd h' h⟩
  choose U x₀ y₀ hU using hj
  refine ⟨{ F := finFrame s, L := L, ℓ := l, pos := fun i t => offset l i + t, X := X, m := m,
            U := U, x₀ := x₀, y₀ := y₀, m_pos := hm, ℓ_pos := hl, pos_lt := ?_,
            pos_succ := fun i t => rfl, pos_inj := ?_, X_zero := x1, X_last := x2, digit := x3,
            join := hU }, rfl⟩
  · intro i t ht
    have := offset_le l i
    change offset l i + t < _
    omega
  · intro i t i' t' ht ht' h
    have h : offset l i + t = offset l i' + t' := h
    rcases lt_trichotomy i i' with e | rfl | e
    · have := offset_lt l e; omega
    · exact ⟨rfl, by omega⟩
    · have := offset_lt l e; omega

/-- A family of sets closed under passing to subsets. -/
def IsComplex {V : Type} (T : Set (Finset V)) : Prop := ∀ G ∈ T, ∀ G', G' ⊆ G → G' ∈ T

theorem complexOf_isComplex {V : Type} [LinearOrder V] [Fintype V] [OrderBot V] {d : ℕ}
    {R E : Set (Finset V)} (hE : IsExtra d E) : IsComplex (complexOf d R E) := by
  intro G hG G' h
  rcases eq_or_ne G' G with rfl | hne
  · exact hG
  · left
    have h1 := card_lt_card (h.ssubset_of_ne hne)
    have h2 := card_le hE hG
    omega

/-- The capacity: the number of digits that fit on the list. -/
theorem capacity {n : ℕ} (hn : 27 ≤ n) :
    (n - 14).choose (n / 2 - 1) + 2 ≤ (words (n - 13) (n - 12 - n / 2)).length := by
  have h := words_length_ge (n - 13) (n - 12 - n / 2) (by omega) (by omega)
  have e1 : (n - 13 - 1).choose (n - 12 - n / 2 - 1) = (n - 14).choose (n / 2 - 1) := by
    rw [show n - 13 - 1 = n - 14 by omega, show n - 12 - n / 2 - 1 = n - 14 - (n / 2 - 1) by omega]
    exact Nat.choose_symm (by omega)
  have e2 : 2 ≤ (n - 13 - 2).choose (n - 12 - n / 2 - 1) := by
    have h1 : n - 13 - 2 ≤ (n - 13 - 2).choose (n - 12 - n / 2 - 1) := by
      obtain ⟨a, ha⟩ : ∃ a, n - 12 - n / 2 - 1 = a + 1 := ⟨n - 12 - n / 2 - 2, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, n - 13 - 2 = b + 1 := ⟨n - 13 - 3, by omega⟩
      have hab : a < b := by omega
      rw [ha, hb]
      clear * - hab
      induction b generalizing a with
      | zero => omega
      | succ b ih =>
        rw [Nat.choose_succ_succ']
        have p1 : 1 ≤ (b + 1).choose a := Nat.choose_pos (by omega)
        rcases Nat.lt_or_ge a b with h | h
        · have := ih a h; omega
        · obtain rfl : a = b := by omega
          have : (a + 1).choose a = a + 1 := Nat.choose_succ_self_right a
          rw [Nat.choose_self]; omega
    omega
  omega

theorem realize_pos {n : ℕ} (hn : 27 ≤ n) {r : ℕ} (l m : Fin (r + 1) → ℕ) (hl : ∀ i, 0 < l i)
    (hm : ∀ i, 1 ≤ m i) (hml : ∀ i, m i ≤ 2 ^ l i)
    (hcap : ∑ i, l i ≤ (n - 14).choose (n / 2 - 1)) :
    ∃ T : Set (Finset (Fin n)), IsComplex T ∧ (∀ G, G.card ≤ n / 2 + 1 → G ∈ T) ∧
      (∀ G ∈ T, G.card ≤ n / 2 + 2) ∧
      Nonempty (Homology T (n / 2 + 1) ≃+ ∀ i, ZMod (m i)) ∧
      ∀ j, j ≠ n / 2 + 1 → Subsingleton (Homology T j) := by
  have hc := capacity hn
  obtain ⟨L⟩ := exists_layout (s := n - 13) (h := n - 12 - n / 2) (N := ∑ i, l i) (by omega)
    (by omega) (by omega)
  obtain ⟨D, hD⟩ := exists_setup hl hm hml (by omega) L
  obtain ⟨s, hs⟩ : ∃ s, n = s + 12 + 1 := ⟨n - 13, by omega⟩
  subst hs
  have hk : s + 12 + 1 - 13 - (s + 12 + 1 - 12 - (s + 12 + 1) / 2) + 2 = (s + 12 + 1) / 2 + 1 := by
    omega
  have e0 : s + 12 + 1 - 13 = s := by omega
  generalize s + 12 + 1 - 12 - (s + 12 + 1) / 2 = h at *
  generalize s + 12 + 1 - 13 = s' at *
  subst e0
  have hiso := D.homology_eq
  have htop := D.top_vanishes
  rw [hD] at hiso
  rw [hk] at hiso
  rw [show s' - h + 3 = (s' + 12 + 1) / 2 + 2 by omega] at htop
  have hE := D.isExtra
  refine ⟨D.complex, complexOf_isComplex hE, ?_, ?_, hiso, ?_⟩
  · intro G hG; exact Or.inl (by omega)
  · intro G hG; have := card_le hE hG; omega
  · intro j hj
    rcases Nat.lt_trichotomy j ((s' + 12 + 1) / 2 + 2) with h1 | rfl | h1
    · exact homology_low (by omega)
    · exact htop
    · exact homology_high hE (by omega)

theorem realize {n : ℕ} (hn : 27 ≤ n) {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, 2 ≤ m i)
    (hcap : ∑ i, Nat.clog 2 (m i) ≤ (n - 14).choose (n / 2 - 1)) :
    ∃ T : Set (Finset (Fin n)), IsComplex T ∧ (∀ G, G.card ≤ n / 2 + 1 → G ∈ T) ∧
      (∀ G ∈ T, G.card ≤ n / 2 + 2) ∧
      Nonempty (Homology T (n / 2 + 1) ≃+ ∀ i, ZMod (m i)) ∧
      ∀ j, j ≠ n / 2 + 1 → Subsingleton (Homology T j) := by
  cases r with
  | zero =>
    obtain ⟨T, h1, h2, h3, ⟨e⟩, h5⟩ := realize_pos hn (r := 0) (fun _ => 1) (fun _ => 1)
      (by simp) (by simp) (by simp) (by
        simpa using Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos (show n / 2 - 1 ≤ n - 14 by omega)).ne')
    refine ⟨T, h1, h2, h3, ⟨?_⟩, h5⟩
    have s1 : Subsingleton (Fin 1 → ZMod 1) := inferInstance
    have s2 : Subsingleton (Homology T (n / 2 + 1)) := e.toEquiv.subsingleton
    exact { toFun := fun _ => 0, invFun := fun _ => 0, left_inv := fun _ => Subsingleton.elim _ _,
            right_inv := fun _ => Subsingleton.elim _ _, map_add' := fun _ _ => by simp }
  | succ r =>
    exact realize_pos hn (fun i => Nat.clog 2 (m i)) m
      (fun i => Nat.clog_pos (by norm_num) (hm i)) (fun i => by have := hm i; omega)
      (fun i => Nat.le_pow_clog (by norm_num) _) hcap

end HomotopyTypes

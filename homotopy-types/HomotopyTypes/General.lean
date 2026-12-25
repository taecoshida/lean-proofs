module

public import HomotopyTypes.Main

@[expose] public section

/-!
# The realization theorem in all degrees
-/

open Finset

namespace HomotopyTypes

/-- The capacity for `n` vertices and dimension `d`. -/
theorem capacity_general {n d : ℕ} (hd : 3 ≤ d) (hn : d + 13 ≤ n) :
    (n - 14).choose (d - 2) + (n - 15).choose (d - 3) ≤ (words (n - 13) (n - 11 - d)).length := by
  have h := words_length_ge (n - 13) (n - 11 - d) (by omega) (by omega)
  have e1 : (n - 13 - 1).choose (n - 11 - d - 1) = (n - 14).choose (d - 2) := by
    rw [show n - 13 - 1 = n - 14 by omega, show n - 11 - d - 1 = n - 14 - (d - 2) by omega]
    exact Nat.choose_symm (by omega)
  have e2 : (n - 13 - 2).choose (n - 11 - d - 1) = (n - 15).choose (d - 3) := by
    rw [show n - 13 - 2 = n - 15 by omega, show n - 11 - d - 1 = n - 15 - (d - 3) by omega]
    exact Nat.choose_symm (by omega)
  omega

theorem realize_general_pos {n d : ℕ} (hd : 3 ≤ d) (hn : d + 13 ≤ n) {r : ℕ}
    (l m : Fin (r + 1) → ℕ) (hl : ∀ i, 0 < l i) (hm : ∀ i, 1 ≤ m i) (hml : ∀ i, m i ≤ 2 ^ l i)
    (hcap : ∑ i, l i + 2 ≤ (n - 14).choose (d - 2) + (n - 15).choose (d - 3)) :
    ∃ T : Set (Finset (Fin n)), IsComplex T ∧ (∀ G, G.card ≤ d → G ∈ T) ∧
      (∀ G ∈ T, G.card ≤ d + 1) ∧ Nonempty (Homology T d ≃+ ∀ i, ZMod (m i)) ∧
      ∀ j, j ≠ d → Subsingleton (Homology T j) := by
  have hc := capacity_general hd hn
  obtain ⟨L⟩ := exists_layout (s := n - 13) (h := n - 11 - d) (N := ∑ i, l i) (by omega)
    (by omega) (by omega)
  obtain ⟨D, hD⟩ := exists_setup hl hm hml (by omega) L
  obtain ⟨s, hs⟩ : ∃ s, n = s + 12 + 1 := ⟨n - 13, by omega⟩
  subst hs
  have hk : s + 12 + 1 - 13 - (s + 12 + 1 - 11 - d) + 2 = d := by omega
  have e0 : s + 12 + 1 - 13 = s := by omega
  generalize s + 12 + 1 - 11 - d = h at *
  generalize s + 12 + 1 - 13 = s' at *
  subst e0
  have hiso := D.homology_eq
  have htop := D.top_vanishes
  rw [hD, hk] at hiso
  rw [show s' - h + 3 = d + 1 by omega] at htop
  have hE := D.isExtra
  refine ⟨D.complex, complexOf_isComplex hE, ?_, ?_, hiso, ?_⟩
  · intro G hG; exact Or.inl (by omega)
  · intro G hG; have := card_le hE hG; omega
  · intro j hj
    rcases Nat.lt_trichotomy j (d + 1) with h1 | rfl | h1
    · exact homology_low (by omega)
    · exact htop
    · exact homology_high hE (by omega)

/-- The realization theorem for all `d` with `3 ≤ d ≤ n - 13`. -/
theorem realize_general {n d : ℕ} (hd : 3 ≤ d) (hn : d + 13 ≤ n) {r : ℕ} (m : Fin r → ℕ)
    (hm : ∀ i, 2 ≤ m i)
    (hcap : ∑ i, Nat.clog 2 (m i) + 2 ≤ (n - 14).choose (d - 2) + (n - 15).choose (d - 3)) :
    ∃ T : Set (Finset (Fin n)), IsComplex T ∧ (∀ G, G.card ≤ d → G ∈ T) ∧
      (∀ G ∈ T, G.card ≤ d + 1) ∧ Nonempty (Homology T d ≃+ ∀ i, ZMod (m i)) ∧
      ∀ j, j ≠ d → Subsingleton (Homology T j) := by
  cases r with
  | zero =>
    have c1 : n - 14 ≤ (n - 14).choose (d - 2) := by
      obtain ⟨a, ha⟩ : ∃ a, d - 2 = a + 1 := ⟨d - 3, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, n - 14 = b + 1 := ⟨n - 15, by omega⟩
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
    have c2 : 1 ≤ (n - 15).choose (d - 3) := Nat.choose_pos (by omega)
    obtain ⟨T, h1, h2, h3, ⟨e⟩, h5⟩ := realize_general_pos hd hn (r := 0) (fun _ => 1) (fun _ => 1)
      (by simp) (by simp) (by simp) (by simp; omega)
    refine ⟨T, h1, h2, h3, ⟨?_⟩, h5⟩
    have s1 : Subsingleton (Fin 1 → ZMod 1) := inferInstance
    have s2 : Subsingleton (Homology T d) := e.toEquiv.subsingleton
    exact { toFun := fun _ => 0, invFun := fun _ => 0, left_inv := fun _ => Subsingleton.elim _ _,
            right_inv := fun _ => Subsingleton.elim _ _, map_add' := fun _ _ => by simp }
  | succ r =>
    exact realize_general_pos hd hn (fun i => Nat.clog 2 (m i)) m
      (fun i => Nat.clog_pos (by norm_num) (hm i)) (fun i => by have := hm i; omega)
      (fun i => Nat.le_pow_clog (by norm_num) _) hcap

end HomotopyTypes

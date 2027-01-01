module
public import FlexibleLines
@[expose] public section

open Finset HomotopyTypes HomotopyTypes.Blocks
namespace Registers
noncomputable section
/-! Separated tracks of arbitrary width. The auxiliary vertex at a column
is its ordered pair with a field index. Two matching columns are precisely
the two common auxiliary vertices in the move condition. -/

structure Wide (s k N w p : ℕ) (e : Color ↪ Fin w) where
  S : ℕ → Finset (Fin s)
  b : ℕ → Fin w → Fin w ×ₗ Fin p
  c : ℕ → Color
  col_b : ∀ τ x, (ofLex (b τ x)).1 = x
  card_eq : ∀ τ < N, (S τ).card = k
  inj : ∀ τ < N, ∀ τ' < N, ∀ x y, x ≠ y → S τ = S τ' → b τ x = b τ' x → b τ y = b τ' y → τ = τ'
  c_ne : ∀ τ < N, c τ ≠ c (τ + 1)
  step : ∀ τ, τ + 1 < N →
    (b (τ + 1) = b τ ∧ ∃ (V : Finset (Fin s)) (x y : Fin s), x ∈ V ∧ y ∈ V ∧
      V.erase x = S τ ∧ V.erase y = S (τ + 1) ∧ S τ ≠ S (τ + 1) ∧
      ∀ w ∈ V, ∀ v < N, V.erase w = S v → ∀ x y, x ≠ y →
        b v x = b τ x → b v y = b τ y →
        c v = c (τ + 1) ∨ c (v + 1) = c (τ + 1) → v = τ ∨ v = τ + 1) ∨
    (S (τ + 1) = S τ ∧ b (τ + 1) (e (c (τ + 1))) = b τ (e (c (τ + 1))) ∧
      ∀ x, x ≠ e (c (τ + 1)) → b (τ + 1) x ≠ b τ x)

theorem exists_track {s k M p w : ℕ} (cols : Color ↪ Fin w) (hM : 0 < M) (L : Layout s k M) (hc : L.col M ≠ L.col 0)
    (hp : p.Prime) (hw : w ≤ p) (h3 : 3 ≤ p) :
    Nonempty (Wide s k (M * ((p - 1) * (p - 1))) w p cols) := by
  classical
  obtain ⟨B, hB, hB'⟩ := Registers.exists_blocks hp hw h3 (cols.injective.ne hc)
  let S : ℕ → Finset (Fin s) := fun τ =>
    if τ / M % 2 = 0 then L.S (τ % M) else L.S (M - 1 - τ % M)
  let c : ℕ → Color := fun τ => if τ / M % 2 = 0 then L.col (τ % M) else L.col (M - τ % M)
  let b : ℕ → Fin w → Fin w ×ₗ Fin p := fun τ x => toLex (x, B (τ / M) x)
  have dv : ∀ j u, u < M → (M * j + u) / M = j ∧ (M * j + u) % M = u := by
    intro j u hu
    exact ⟨by rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hu, add_zero],
      by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu]⟩
  have split : ∀ τ < M * ((p - 1) * (p - 1)), ∃ j u, τ = M * j + u ∧ u < M ∧
      j < (p - 1) * (p - 1) := by
    intro τ hτ
    exact ⟨τ / M, τ % M, (Nat.div_add_mod τ M).symm, Nat.mod_lt _ hM,
      Nat.div_lt_of_lt_mul hτ⟩
  have hS : ∀ j u, u < M → S (M * j + u) = if j % 2 = 0 then L.S u else L.S (M - 1 - u) := by
    intro j u hu; simp only [S, (dv j u hu).1, (dv j u hu).2]
  have hcol : ∀ j u, u < M → c (M * j + u) = if j % 2 = 0 then L.col u else L.col (M - u) := by
    intro j u hu; simp only [c, (dv j u hu).1, (dv j u hu).2]
  have hcol' : ∀ j u, u < M → c (M * j + u + 1) =
      if j % 2 = 0 then L.col (u + 1) else L.col (M - 1 - u) := by
    intro j u hu
    rcases Nat.lt_or_ge (u + 1) M with h | h
    · rw [add_assoc, hcol j (u + 1) h, show M - (u + 1) = M - 1 - u by omega]
    · obtain rfl : M = u + 1 := by omega
      rw [show (u + 1) * j + u + 1 = (u + 1) * (j + 1) + 0 by ring, hcol (j + 1) 0 (by omega)]
      rcases Nat.mod_two_eq_zero_or_one j with e | e
      · rw [ite_eq_right (by omega), ite_eq_left e, Nat.sub_zero]
      · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; congr 1; omega
  have hb : ∀ j u, u < M → b (M * j + u) = fun x => toLex (x, B j x) := by
    intro j u hu; funext x; simp only [b, (dv j u hu).1]
  have lexinj : ∀ {x : Fin w} {y z : Fin p}, (toLex (x, y) : Fin w ×ₗ Fin p) = toLex (x, z) → y = z := by
    intro x y z h
    exact (Prod.mk.inj (toLex.injective h)).2
  refine ⟨{ S := S, b := b, c := c, col_b := fun _ _ => rfl,
            card_eq := ?_, inj := ?_, c_ne := ?_, step := ?_ }⟩
  · intro τ hτ
    obtain ⟨j, u, rfl, hu, -⟩ := split τ hτ
    rw [hS j u hu]
    split_ifs
    · exact L.card_eq _ hu
    · exact L.card_eq _ (by omega)
  · intro τ hτ τ' hτ' x y hxy h1 h2 h3
    obtain ⟨j, u, rfl, hu, hj⟩ := split τ hτ
    obtain ⟨j', u', rfl, hu', hj'⟩ := split τ' hτ'
    rw [hb j u hu, hb j' u' hu'] at h2 h3
    obtain rfl := hB j hj j' hj' x y hxy (lexinj h2) (lexinj h3)
    rw [hS j u hu, hS j u' hu'] at h1
    split_ifs at h1
    · rw [L.inj _ hu _ hu' h1]
    · have := L.inj _ (by omega) _ (by omega) h1
      congr 1; omega
  · intro τ hτ
    obtain ⟨j, u, rfl, hu, -⟩ := split τ hτ
    rw [hcol j u hu, hcol' j u hu]
    split_ifs
    · exact L.col_ne u hu
    · have := L.col_ne (M - 1 - u) (by omega)
      rw [show M - 1 - u + 1 = M - u by omega] at this
      exact this.symm
  · intro τ hτ
    obtain ⟨j, u, rfl, hu, hj⟩ := split τ (by omega)
    rw [hcol' j u hu]
    rcases Nat.lt_or_ge (u + 1) M with h | h
    · -- the set moves
      left
      refine ⟨by rw [add_assoc, hb j (u + 1) h, hb j u hu], ?_⟩
      rw [hS j u hu, add_assoc, hS j (u + 1) h, hb j u hu]
      -- the positions with the same block
      have same : ∀ v < M * ((p - 1) * (p - 1)), ∀ x y, x ≠ y →
          b v x = toLex (x, B j x) → b v y = toLex (y, B j y) →
          ∃ u', u' < M ∧ v = M * j + u' := by
        intro v hv x y hx h1 h2
        obtain ⟨j', u', rfl, hu', hj'⟩ := split v hv
        rw [hb j' u' hu'] at h1 h2
        obtain rfl := hB j' hj' j hj x y hx (lexinj h1) (lexinj h2)
        exact ⟨u', hu', rfl⟩
      rcases Nat.mod_two_eq_zero_or_one j with e | e
      · simp only [e, ite_true]
        obtain ⟨V, x, y, h1, h2, h3, h4, h5⟩ := L.join u h
        refine ⟨V, x, y, h1, h2, h3, h4, fun h' => ?_, ?_⟩
        · have := L.inj _ hu _ h h'; omega
        intro w hw v hv h6 z t hz h7 h8 h9
        obtain ⟨u', hu', rfl⟩ := same v hv z t hz h7 h8
        rw [hS j u' hu', ite_eq_left e] at h6
        rw [hcol j u' hu', hcol' j u' hu', ite_eq_left e, ite_eq_left e] at h9
        have := h5 w hw u' hu' h6 h9
        omega
      · have e' : ¬ j % 2 = 0 := by omega
        simp only [e', ite_false]
        obtain ⟨V, x, y, h1, h2, h3, h4, h5⟩ := L.join (M - 1 - (u + 1)) (by omega)
        rw [show M - 1 - (u + 1) + 1 = M - 1 - u by omega] at h4 h5
        refine ⟨V, y, x, h2, h1, h4, h3, fun h' => ?_, ?_⟩
        · have := L.inj _ (by omega) _ (by omega) h'; omega
        intro w hw v hv h6 z t hz h7 h8 h9
        obtain ⟨u', hu', rfl⟩ := same v hv z t hz h7 h8
        rw [hS j u' hu', ite_eq_right e'] at h6
        rw [hcol j u' hu', hcol' j u' hu', ite_eq_right e', ite_eq_right e'] at h9
        have := h5 w hw (M - 1 - u') (by omega) h6 (by
          rw [show M - 1 - u' + 1 = M - u' by omega]; exact h9.symm)
        omega
    · -- the block changes
      right
      obtain rfl : M = u + 1 := by omega
      have e0 : (u + 1) * j + u + 1 = (u + 1) * (j + 1) + 0 := by ring
      have hj1 : j + 1 < (p - 1) * (p - 1) := by
        rw [show (u + 1) * j + u + 1 = (u + 1) * (j + 1) by ring] at hτ
        exact Nat.lt_of_mul_lt_mul_left hτ
      have hshare : B (j + 1) (cols (if j % 2 = 0 then L.col (u + 1) else L.col (u + 1 - 1 - u))) =
          B j (cols (if j % 2 = 0 then L.col (u + 1) else L.col (u + 1 - 1 - u))) := by
        rcases Nat.mod_two_eq_zero_or_one j with e | e
        · rw [ite_eq_left e]; exact (hB' j).1 e
        · rw [ite_eq_right (by omega), show u + 1 - 1 - u = 0 by omega]; exact (hB' j).2 e
      rw [e0, hS (j + 1) 0 (by omega), hS j u hu, hb (j + 1) 0 (by omega), hb j u hu]
      refine ⟨?_, ?_, ?_⟩
      · rcases Nat.mod_two_eq_zero_or_one j with e | e
        · rw [ite_eq_right (by omega), ite_eq_left e]; congr 1
        · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; congr 1; omega
      · change toLex (_, _) = toLex (_, _)
        rw [hshare]
      · intro x hx h'
        have := hB (j + 1) hj1 j hj x _ hx (lexinj h') hshare
        omega
end
end Registers

module

public import PteEleven.Basic

@[expose] public section

/-! # Lower bounds at the primes three, five and seven -/

set_option linter.concreteInstances false

namespace PteEleven

/-- Some child has at least the average occupancy. -/
theorem Node.exists_large {p : ℕ} [hp : Fact p.Prime] {m ν b : ℕ} (h : Node p m ν) (hν : 1 ≤ ν)
    (hb : p * b < m) : ∃ n, b < n ∧ n ≤ ν ∧ Node p n (ν - n) := by
  obtain ⟨n, hs, hn⟩ := h.step hν
  by_contra hcon
  push Not at hcon
  have : ∑ r, n r ≤ ∑ _r : ZMod p, b := Finset.sum_le_sum fun r _ => by
    by_contra hlt
    exact hcon (n r) (by omega) (hn r).1 (hn r).2
  rw [hs, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at this
  omega

theorem one_le_of_node {p : ℕ} [Fact p.Prime] {m ν : ℕ} (h : Node p m ν) (hpm : ¬ p ∣ m)
    (hm : p ≤ m) : 1 ≤ ν := by
  by_contra h0
  obtain rfl : ν = 0 := by omega
  have := h.terminal_lt hpm
  omega

theorem triadic_le {ν : ℕ} (h : Node 3 11 ν) : 6 ≤ ν := by
  obtain ⟨n, h1, h2, h3⟩ := h.exists_large (b := 3)
    (one_le_of_node h (by norm_num) (by norm_num)) (by norm_num)
  by_contra hlt
  have hn : n = 4 ∨ n = 5 := by omega
  have h4 : 1 ≤ ν - n := one_le_of_node h3 (by rcases hn with rfl | rfl <;> norm_num) (by omega)
  obtain ⟨n', h5, h6, -⟩ := h3.exists_large (b := 1) h4 (by omega)
  omega

theorem pentadic_le [Fact (Nat.Prime 5)] {ν : ℕ} (h : Node 5 11 ν) : 3 ≤ ν := by
  obtain ⟨n, h1, h2, -⟩ := h.exists_large (b := 2)
    (one_le_of_node h (by norm_num) (by norm_num)) (by norm_num)
  omega

theorem heptadic_le [Fact (Nat.Prime 7)] {ν : ℕ} (h : Node 7 11 ν) : 2 ≤ ν := by
  obtain ⟨n, h1, h2, -⟩ := h.exists_large (b := 1)
    (one_le_of_node h (by norm_num) (by norm_num)) (by norm_num)
  omega

end PteEleven

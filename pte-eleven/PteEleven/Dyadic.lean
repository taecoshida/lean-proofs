module

public import PteEleven.Basic

@[expose] public section

/-!
# The dyadic bound

At `p = 2` the cofactors are also followed modulo four. This excludes terminal nodes of size eight,
and shows that a terminal node of size four has a sibling of odd size.
-/

open Polynomial

namespace PteEleven

/-- `U ≡ u (1 + 2 k X)` modulo four, with `u` a unit. -/
def Form (k : ℕ) (U : ℤ_[2][X]) : Prop :=
  ∃ u : ℤ_[2], ∃ V : ℤ_[2][X], PadicInt.toZMod u ≠ 0 ∧
    U = C u * (1 + 2 * (k : ℤ_[2][X]) * X) + 4 * V

theorem two_toZMod : PadicInt.toZMod (2 : ℤ_[2]) = 0 := by
  rw [map_ofNat]; decide

theorem Form.unitConst {k : ℕ} {U : ℤ_[2][X]} (h : Form k U) : UnitConst U := by
  obtain ⟨u, V, hu, rfl⟩ := h
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat C 2, show (OfNat.ofNat 2 : ZMod 2) = 0 by decide, C_0]
  have h4 : (4 : (ZMod 2)[X]) = 0 := by
    rw [show (4 : (ZMod 2)[X]) = 2 * 2 by norm_num, h2, zero_mul]
  exact ⟨_, hu, by simp [h2, h4]⟩

theorem odd_eq {x : ℤ_[2]} (h : PadicInt.toZMod x ≠ 0) : ∃ t : ℤ_[2], x = 1 + 2 * t := by
  have h1 : PadicInt.toZMod (x - 1) = 0 := by
    rw [map_sub, map_one]
    generalize PadicInt.toZMod x = y at h
    revert h; revert y; decide
  obtain ⟨t, ht⟩ := toZMod_eq_zero.mp h1
  exact ⟨t, by push_cast at ht; rw [← ht]; ring⟩

theorem outer_form (r : ZMod 2) {O : Multiset ℤ_[2]} (h : ∀ a ∈ O, PadicInt.toZMod a ≠ r) :
    Form O.card (outer (rep r) ((2 : ℕ) : ℤ_[2]) O) := by
  induction O using Multiset.induction_on with
  | empty => exact ⟨1, 0, by simp, by simp⟩
  | cons a O ih =>
    obtain ⟨u, V, hu, e⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have ho : PadicInt.toZMod (rep r - a) ≠ 0 := by
      rw [map_sub, toZMod_rep]
      exact sub_ne_zero.mpr (Ne.symm (h a (Multiset.mem_cons_self a O)))
    obtain ⟨t, ht⟩ := odd_eq ho
    refine ⟨u * (rep r - a), -C t * X * C u * (1 + 2 * (O.card : ℤ_[2][X]) * X)
      + (C (rep r - a) + 2 * X) * V + C (rep r - a) * C u * (O.card : ℤ_[2][X]) * X ^ 2, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hu ho
    · have hC : (C (((2 : ℕ) : ℤ_[2])) : ℤ_[2][X]) = 2 := by
        rw [Nat.cast_ofNat, map_ofNat]
      rw [outer_cons, e, hC, Multiset.card_cons, C_mul, ht]
      simp only [map_add, map_mul, map_one, C_ofNat, Nat.cast_add, Nat.cast_one]
      ring

theorem comp_form {k : ℕ} {U : ℤ_[2][X]} (h : Form k U) (r : ℤ_[2]) :
    Form 0 (U.comp (C r + C (((2 : ℕ) : ℤ_[2])) * X)) := by
  obtain ⟨u, V, hu, rfl⟩ := h
  refine ⟨u * (1 + 2 * k * r), C u * (k : ℤ_[2][X]) * X +
    V.comp (C r + C (((2 : ℕ) : ℤ_[2])) * X), ?_, ?_⟩
  · rw [map_mul]
    refine mul_ne_zero hu ?_
    rw [map_add, map_mul, map_mul, two_toZMod]
    simp
  · simp only [add_comp, mul_comp, C_comp, one_comp, X_comp, ofNat_comp, natCast_comp,
      map_add, map_mul, map_one, C_ofNat, map_natCast, Nat.cast_ofNat, Nat.cast_zero]
    ring

theorem Form.mul_zero_form {k : ℕ} {U V : ℤ_[2][X]} (hU : Form k U) (hV : Form 0 V) :
    Form k (U * V) := by
  obtain ⟨u, A, hu, rfl⟩ := hU
  obtain ⟨v, B, hv, rfl⟩ := hV
  refine ⟨u * v, C u * (1 + 2 * (k : ℤ_[2][X]) * X) * B + A * C v + 4 * A * B, ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hu hv
  · simp only [C_mul, Nat.cast_zero]
    ring

/-- A dyadic node of size `m` whose sibling has size `k`, with remaining valuation `ν`. -/
def DNode (m ν k : ℕ) : Prop :=
  ∃ S T : Multiset ℤ_[2], ∃ U W : ℤ_[2][X], ∃ c : ℤ_[2], S.card = m ∧ T.card = m ∧
    Form k U ∧ Form k W ∧ c ≠ 0 ∧ c.valuation = ν ∧ rootPoly S * U - rootPoly T * W = C c

theorem DNode.node {m ν k : ℕ} (h : DNode m ν k) : Node 2 m ν := by
  obtain ⟨S, T, U, W, c, h1, h2, h3, h4, h5⟩ := h
  exact ⟨S, T, U, W, c, h1, h2, h3.unitConst, h4.unitConst, h5⟩

/-- A child of size at least `m / 2`. -/
theorem DNode.step {m ν k : ℕ} (h : DNode m ν k) (hν : 1 ≤ ν) :
    ∃ a b, a + b = m ∧ b ≤ a ∧ a ≤ ν ∧ DNode a (ν - a) b := by
  obtain ⟨S, T, U, W, c, hS, hT, hU, hW, hc, hv, e⟩ := h
  have hsum := sum_count (S.map (PadicInt.toZMod (p := 2)))
  rw [Multiset.card_map, hS] at hsum
  have hs2 : (S.map PadicInt.toZMod).count (0 : ZMod 2) +
      (S.map PadicInt.toZMod).count (1 : ZMod 2) = m := by
    rw [← hsum]
    exact (Fin.sum_univ_two (fun r : Fin 2 =>
      (S.map (PadicInt.toZMod (p := 2))).count (r : ZMod 2))).symm
  have hr : ∃ r : ZMod 2, m ≤ 2 * (S.map PadicInt.toZMod).count r := by
    by_contra hcon
    push Not at hcon
    have h0 := hcon 0
    have h1 := hcon 1
    omega
  obtain ⟨r, hr⟩ := hr
  obtain ⟨I, J, O, Q, c', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    descend hU.unitConst hW.unitConst hc (p_dvd_of_valuation (by omega)) e (by omega) r
  refine ⟨I.card, O.card, by omega, by omega, by omega, I, J, _, _, c', rfl, h2,
    (outer_form r h5).mul_zero_form (comp_form hU _),
    h4 ▸ (outer_form r h6).mul_zero_form (comp_form hW _), h7, by omega, h9⟩

theorem sides {S T : Multiset (ZMod 2)} {c : ZMod 2} (hS : 1 ≤ S.card) (hT : 1 ≤ T.card)
    (hc : c ≠ 0) (e : rootPoly S - rootPoly T = C c) :
    ((∀ x ∈ S, x = 0) ∧ ∀ y ∈ T, y = 1) ∨ ((∀ x ∈ S, x = 1) ∧ ∀ y ∈ T, y = 0) := by
  have hdis : ∀ x ∈ S, ∀ y ∈ T, x ≠ y := by
    rintro x hx y hy rfl
    have := congrArg (Polynomial.eval x) e
    rw [eval_sub, rootPoly_eval_mem hx, rootPoly_eval_mem hy, eval_C, sub_zero] at this
    exact hc this.symm
  obtain ⟨s, hs⟩ := Multiset.card_pos_iff_exists_mem.mp hS
  obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.mp hT
  have key : ∀ s t x y : ZMod 2, s ≠ t → x ≠ t → s ≠ y → (s = 0 ∧ x = 0 ∧ y = 1) ∨
      (s = 1 ∧ x = 1 ∧ y = 0) := by decide
  rcases (show s = 0 ∨ s = 1 from (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) s) with h0 | h0
  · refine Or.inl ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rcases key s t x t (hdis s hs t ht) (hdis x hx t ht) (hdis s hs t ht) with h | h
      · exact h.2.1
      · exact absurd (h0.symm.trans h.1) (by decide)
    · rcases key s t s y (hdis s hs t ht) (hdis s hs t ht) (hdis s hs y hy) with h | h
      · exact h.2.2
      · exact absurd (h0.symm.trans h.1) (by decide)
  · refine Or.inr ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rcases key s t x t (hdis s hs t ht) (hdis x hx t ht) (hdis s hs t ht) with h | h
      · exact absurd (h0.symm.trans h.1) (by decide)
      · exact h.2.1
    · rcases key s t s y (hdis s hs t ht) (hdis s hs t ht) (hdis s hs y hy) with h | h
      · exact absurd (h0.symm.trans h.1) (by decide)
      · exact h.2.2

theorem rootPoly_const {R : Type*} [CommRing R] {S : Multiset R} {a : R} (h : ∀ x ∈ S, x = a) :
    rootPoly S = (X - C a) ^ S.card := by
  rw [Multiset.eq_replicate_card.mpr h, rootPoly, Multiset.map_replicate,
    Multiset.prod_replicate, Multiset.card_replicate]

/-- The intermediate binomial coefficients of the size of a terminal node are even. -/
theorem DNode.choose_even {m k : ℕ} (h : DNode m 0 k) {j : ℕ} (hj : 0 < j) (hjm : j < m) :
    2 ∣ m.choose j := by
  obtain ⟨S, T, U, W, c, hS, hT, hU, hW, hc, hv, e⟩ := h
  obtain ⟨c', hc', e'⟩ := terminal_data (by omega) hS hT hU.unitConst hW.unitConst hc hv e
  have cS : (S.map (PadicInt.toZMod (p := 2))).card = m := by rw [Multiset.card_map, hS]
  have cT : (T.map (PadicInt.toZMod (p := 2))).card = m := by rw [Multiset.card_map, hT]
  have hX : (X - C 1 : (ZMod 2)[X]) = X + 1 := by
    rw [C_1, sub_eq_add_neg, ← C_1, ← C_neg, show (-1 : ZMod 2) = 1 by decide]
  rw [← ZMod.natCast_eq_zero_iff]
  have hm : j ≠ m := by omega
  have hj0 : j ≠ 0 := by omega
  rcases sides (by omega) (by omega) hc' e' with ⟨a, b⟩ | ⟨a, b⟩
  all_goals
    rw [rootPoly_const a, rootPoly_const b, cS, cT, hX, C_0, sub_zero] at e'
    have := congrArg (fun f => f.coeff j) e'
    simp only [coeff_sub, coeff_X_pow, coeff_X_add_one_pow, coeff_C, ite_eq_right hm,
      ite_eq_right hj0, zero_sub, sub_zero, neg_eq_zero] at this
    exact this

/-! ### Computation modulo four -/

theorem four_zero : (4 : ZMod (2 ^ 2)) = 0 := by decide

theorem evenPoly (M : Multiset (ZMod (2 ^ 2))) (h : ∀ x ∈ M, ∃ y, x = 2 * y) :
    ∃ s, rootPoly M * X = X ^ M.card * (X - C (2 * s)) := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a M ih =>
    obtain ⟨s, hs⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    obtain ⟨y, rfl⟩ := h a (Multiset.mem_cons_self a M)
    refine ⟨y + s, ?_⟩
    have hz : (C (2 * y) * C (2 * s) : (ZMod (2 ^ 2))[X]) = 0 := by
      rw [← C_mul, show 2 * y * (2 * s) = 4 * (y * s) by ring, four_zero, zero_mul, C_0]
    rw [rootPoly_cons, mul_assoc, hs, Multiset.card_cons, mul_add, C_add]
    linear_combination X ^ M.card * hz

theorem rootPoly_shift {R : Type*} [CommRing R] (M : Multiset R) :
    rootPoly (M.map fun x => 1 + x) = (rootPoly M).comp (X - 1) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, rootPoly_cons, ih, rootPoly_cons, mul_comp, sub_comp, X_comp, C_comp]
    congr 1
    rw [C_add, C_1]; ring

theorem oddPoly (M : Multiset (ZMod (2 ^ 2))) (h : ∀ x ∈ M, ∃ y, x = 1 + 2 * y) :
    ∃ s, rootPoly M * (X - 1) = (X - 1) ^ M.card * (X - 1 - C (2 * s)) := by
  obtain ⟨s, hs⟩ := evenPoly (M.map fun x => x - 1) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨y, rfl⟩ := h a ha
    exact ⟨y, by ring⟩)
  refine ⟨s, ?_⟩
  have h1 := congrArg (fun f => f.comp (X - 1)) hs
  simp only [mul_comp, X_comp, pow_comp, sub_comp, C_comp, Multiset.card_map] at h1
  rw [← rootPoly_shift, Multiset.map_map] at h1
  simpa using h1

/-- The identity modulo four at a terminal node whose first multiset is even and whose second is
odd. -/
theorem modFour {S T : Multiset ℤ_[2]} {U W : ℤ_[2][X]} {c : ℤ_[2]} {m k : ℕ}
    (hS : S.card = m) (hT : T.card = m) (hU : Form k U) (hW : Form k W)
    (hc : PadicInt.toZMod c ≠ 0) (e : rootPoly S * U - rootPoly T * W = C c)
    (h0 : ∀ x ∈ S.map (PadicInt.toZMod (p := 2)), x = 0)
    (h1 : ∀ x ∈ T.map (PadicInt.toZMod (p := 2)), x = 1) :
    ∃ s t u w d l : ZMod (2 ^ 2), l = k ∧
      C (1 + 2 * u) * (X ^ m * (X - C (2 * s)) * (X - 1)) -
        C (1 + 2 * w) * ((X - 1) ^ m * (X - 1 - C (2 * t)) * X) =
      C (1 + 2 * d) * (X * (X - 1)) * (1 + C (2 * l) * X) := by
  let φ := PadicInt.toZModPow (p := 2) 2
  obtain ⟨u, V, hu, rfl⟩ := hU
  obtain ⟨w, V', hw, rfl⟩ := hW
  obtain ⟨u, rfl⟩ := odd_eq hu
  obtain ⟨w, rfl⟩ := odd_eq hw
  obtain ⟨d, rfl⟩ := odd_eq hc
  obtain ⟨s, hs⟩ := evenPoly (S.map φ) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨b, hb⟩ := toZMod_eq_zero.mp (h0 _ (Multiset.mem_map_of_mem _ ha))
    exact ⟨φ b, by rw [hb, map_mul, Nat.cast_ofNat, map_ofNat]⟩)
  obtain ⟨t, ht⟩ := oddPoly (T.map φ) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨b, hb⟩ := odd_eq (x := a) (by
      rw [h1 _ (Multiset.mem_map_of_mem _ ha)]; decide)
    exact ⟨φ b, by rw [hb, map_add, map_mul, map_one, map_ofNat]⟩)
  rw [Multiset.card_map, hS] at hs
  rw [Multiset.card_map, hT] at ht
  have f4 : (4 : (ZMod (2 ^ 2))[X]) = 0 := by
    rw [← map_ofNat C 4, show (OfNat.ofNat 4 : ZMod (2 ^ 2)) = 0 by decide, C_0]
  have e := congrArg (Polynomial.map φ) e
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, rootPoly_map, map_C,
    Polynomial.map_one, map_X, Polynomial.map_ofNat, Polynomial.map_natCast, f4, zero_mul,
    add_zero, map_add, map_mul, map_one, map_ofNat] at e
  refine ⟨s, t, φ u, φ w, φ d, k, rfl, ?_⟩
  simp only [map_add, map_mul, map_one, C_ofNat, map_natCast] at hs ht ⊢
  linear_combination (1 + 2 * (k : (ZMod (2 ^ 2))[X]) * X) * X * (X - 1) * e
    - (1 + 2 * C (φ u)) * (X - 1) * hs + (1 + 2 * C (φ w)) * X * ht
    - ((k : (ZMod (2 ^ 2))[X]) * X + (k : (ZMod (2 ^ 2))[X]) ^ 2 * X ^ 2) *
      ((1 + 2 * C (φ u)) * (rootPoly (S.map φ)) - (1 + 2 * C (φ w)) * rootPoly (T.map φ))
      * X * (X - 1) * f4

theorem eight_mod_four (s t u w d l : ZMod (2 ^ 2)) :
    ¬ (C (1 + 2 * u) * (X ^ 8 * (X - C (2 * s)) * (X - 1)) -
        C (1 + 2 * w) * ((X - 1) ^ 8 * (X - 1 - C (2 * t)) * X) =
      C (1 + 2 * d) * (X * (X - 1)) * (1 + C (2 * l) * X)) := by
  intro h
  have e : C (1 + 2 * u) * (X ^ 8 * (X - C (2 * s)) * (X - 1)) -
        C (1 + 2 * w) * ((X - 1) ^ 8 * (X - 1 - C (2 * t)) * X) =
      C (2 * u - 2 * w) * X ^ 10
      + C (-(1 + 2 * u) * (1 + 2 * s) + (1 + 2 * w) * (9 + 2 * t)) * X ^ 9
      + C ((1 + 2 * u) * (2 * s) - (1 + 2 * w) * (36 + 16 * t)) * X ^ 8
      + C ((1 + 2 * w) * (84 + 56 * t)) * X ^ 7
      + C (-(1 + 2 * w) * (126 + 112 * t)) * X ^ 6
      + C ((1 + 2 * w) * (126 + 140 * t)) * X ^ 5
      + C (-(1 + 2 * w) * (84 + 112 * t)) * X ^ 4
      + C ((1 + 2 * w) * (36 + 56 * t)) * X ^ 3
      + C (-(1 + 2 * w) * (9 + 16 * t)) * X ^ 2
      + C ((1 + 2 * w) * (1 + 2 * t)) * X := by
    simp only [map_add, map_sub, map_mul, map_neg, map_one, C_ofNat]
    ring
  have e2 : C (1 + 2 * d) * (X * (X - 1)) * (1 + C (2 * l) * X) =
      C ((1 + 2 * d) * (2 * l)) * X ^ 3 + C ((1 + 2 * d) * (1 - 2 * l)) * X ^ 2
      + C (-(1 + 2 * d)) * X := by
    simp only [map_add, map_sub, map_mul, map_neg, map_one, C_ofNat]
    ring
  rw [e, e2] at h
  have h6 := congrArg (fun f => f.coeff 6) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X] at h6
  norm_num at h6
  revert h6
  clear e e2 h
  revert w t
  decide

theorem four_mod_four (s t u w d l : ZMod (2 ^ 2))
    (h : C (1 + 2 * u) * (X ^ 4 * (X - C (2 * s)) * (X - 1)) -
        C (1 + 2 * w) * ((X - 1) ^ 4 * (X - 1 - C (2 * t)) * X) =
      C (1 + 2 * d) * (X * (X - 1)) * (1 + C (2 * l) * X)) : 2 * l ≠ 0 := by
  have e : C (1 + 2 * u) * (X ^ 4 * (X - C (2 * s)) * (X - 1)) -
        C (1 + 2 * w) * ((X - 1) ^ 4 * (X - 1 - C (2 * t)) * X) =
      C (2 * u - 2 * w) * X ^ 6
      + C (-(1 + 2 * u) * (1 + 2 * s) + (1 + 2 * w) * (5 + 2 * t)) * X ^ 5
      + C ((1 + 2 * u) * (2 * s) - (1 + 2 * w) * (10 + 8 * t)) * X ^ 4
      + C ((1 + 2 * w) * (10 + 12 * t)) * X ^ 3
      + C (-(1 + 2 * w) * (5 + 8 * t)) * X ^ 2
      + C ((1 + 2 * w) * (1 + 2 * t)) * X := by
    simp only [map_add, map_sub, map_mul, map_neg, map_one, C_ofNat]
    ring
  have e2 : C (1 + 2 * d) * (X * (X - 1)) * (1 + C (2 * l) * X) =
      C ((1 + 2 * d) * (2 * l)) * X ^ 3 + C ((1 + 2 * d) * (1 - 2 * l)) * X ^ 2
      + C (-(1 + 2 * d)) * X := by
    simp only [map_add, map_sub, map_mul, map_neg, map_one, C_ofNat]
    ring
  rw [e, e2] at h
  have h3 := congrArg (fun f => f.coeff 3) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X] at h3
  norm_num at h3
  intro hl
  rw [hl, mul_zero] at h3
  revert h3
  clear e e2 h hl
  revert w t
  decide

theorem DNode.modFour {m k : ℕ} (h : DNode m 0 k) (hm : 1 ≤ m) :
    ∃ s t u w d l : ZMod (2 ^ 2), l = k ∧
      C (1 + 2 * u) * (X ^ m * (X - C (2 * s)) * (X - 1)) -
        C (1 + 2 * w) * ((X - 1) ^ m * (X - 1 - C (2 * t)) * X) =
      C (1 + 2 * d) * (X * (X - 1)) * (1 + C (2 * l) * X) := by
  obtain ⟨S, T, U, W, c, hS, hT, hU, hW, hc, hv, e⟩ := h
  obtain ⟨c', hc', e'⟩ := terminal_data hm hS hT hU.unitConst hW.unitConst hc hv e
  have hc2 := toZMod_ne_zero_of_valuation hc hv
  rcases sides (by rw [Multiset.card_map]; omega) (by rw [Multiset.card_map]; omega) hc' e' with
    ⟨a, b⟩ | ⟨a, b⟩
  · exact PteEleven.modFour hS hT hU hW hc2 e a b
  · refine PteEleven.modFour (c := -c) hT hS hW hU (by rwa [map_neg, neg_ne_zero]) ?_ b a
    rw [C_neg, ← e]; ring

theorem DNode.not_eight {k : ℕ} (h : DNode 8 0 k) : False := by
  obtain ⟨s, t, u, w, d, l, -, e⟩ := h.modFour (by norm_num)
  exact eight_mod_four s t u w d l e

theorem DNode.not_four_two (h : DNode 4 0 2) : False := by
  obtain ⟨s, t, u, w, d, l, hl, e⟩ := h.modFour (by norm_num)
  exact four_mod_four s t u w d l e (by rw [hl]; decide)

/-- The dyadic lower bound. -/
theorem DNode.eleven_le {ν : ℕ} (h : DNode 11 ν 0) : 11 ≤ ν := by
  have nt : ∀ m k, DNode m 0 k → m ≠ 3 ∧ m ≠ 6 ∧ m ≠ 7 ∧ m ≠ 8 ∧ m ≠ 9 ∧ m ≠ 10 ∧ m ≠ 11 := by
    intro m k hn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact absurd (hn.choose_even (j := 1) (by norm_num) (by norm_num)) (by decide)
    · exact absurd (hn.choose_even (j := 2) (by norm_num) (by norm_num)) (by decide)
    · exact absurd (hn.choose_even (j := 1) (by norm_num) (by norm_num)) (by decide)
    · exact hn.not_eight
    · exact absurd (hn.choose_even (j := 1) (by norm_num) (by norm_num)) (by decide)
    · exact absurd (hn.choose_even (j := 2) (by norm_num) (by norm_num)) (by decide)
    · exact absurd (hn.choose_even (j := 1) (by norm_num) (by norm_num)) (by decide)
  by_contra hlt
  have h1 : 1 ≤ ν := by
    by_contra h0
    obtain rfl : ν = 0 := by omega
    exact (nt _ _ h).2.2.2.2.2.2 rfl
  obtain ⟨a, b, hab, hba, haν, ha⟩ := h.step h1
  have h2 : 1 ≤ ν - a := by
    by_contra h0
    rw [show ν - a = 0 by omega] at ha
    have := nt _ _ ha
    omega
  obtain ⟨a', b', hab', hba', haν', ha'⟩ := ha.step h2
  obtain rfl : a = 6 := by omega
  rcases (show a' = 3 ∨ a' = 4 by omega) with rfl | rfl
  · by_cases h3 : 1 ≤ ν - 6 - 3
    · obtain ⟨a'', b'', h4, h5, h6, -⟩ := ha'.step h3
      omega
    · rw [show ν - 6 - 3 = 0 by omega] at ha'
      exact (nt _ _ ha').1 rfl
  · rw [show ν - 6 - 4 = 0 by omega, show b' = 2 by omega] at ha'
    exact ha'.not_four_two

end PteEleven

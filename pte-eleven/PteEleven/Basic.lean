module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic

@[expose] public section

/-!
# Balls and occupancies

A *node* records two multisets of `m` roots inside a `p`-adic ball, in the coordinate of that ball,
together with cofactors coming from the roots outside. The step lemma passes to the balls of the
next depth.
-/

open Polynomial

namespace PteEleven

/-- The monic polynomial with the given multiset of roots. -/
noncomputable def rootPoly {R : Type*} [CommRing R] (A : Multiset R) : R[X] :=
  (A.map fun a => X - C a).prod

section Ring
variable {R : Type*} [CommRing R]

@[simp] theorem rootPoly_zero : rootPoly (0 : Multiset R) = 1 := by simp [rootPoly]

@[simp] theorem rootPoly_cons (a : R) (A : Multiset R) :
    rootPoly (a ::ₘ A) = (X - C a) * rootPoly A := by simp [rootPoly]

theorem rootPoly_monic (A : Multiset R) : (rootPoly A).Monic :=
  monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a

theorem rootPoly_map {S : Type*} [CommRing S] (f : R →+* S) (A : Multiset R) :
    (rootPoly A).map f = rootPoly (A.map f) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih => simp [ih]

theorem rootPoly_eval_mem {A : Multiset R} {a : R} (h : a ∈ A) : (rootPoly A).eval a = 0 := by
  obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem h
  simp

theorem rootPoly_natDegree [Nontrivial R] (A : Multiset R) :
    (rootPoly A).natDegree = A.card := natDegree_multiset_prod_X_sub_C_eq_card A

theorem rootPoly_inj [IsDomain R] {A B : Multiset R} (h : rootPoly A = rootPoly B) : A = B := by
  rw [← roots_multiset_prod_X_sub_C A, ← roots_multiset_prod_X_sub_C B]
  exact congrArg roots h

/-- The product of the factors of the roots outside a ball, in the coordinate of the ball. -/
noncomputable def outer (r q : R) (A : Multiset R) : R[X] :=
  (A.map fun a => C (r - a) + C q * X).prod

@[simp] theorem outer_zero (r q : R) : outer r q 0 = 1 := by simp [outer]

@[simp] theorem outer_cons (r q a : R) (A : Multiset R) :
    outer r q (a ::ₘ A) = (C (r - a) + C q * X) * outer r q A := by simp [outer]

end Ring

variable {p : ℕ} [hp : Fact p.Prime]

theorem toZMod_eq_zero {x : ℤ_[p]} : PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

/-- A representative of a residue class. -/
noncomputable def rep (r : ZMod p) : ℤ_[p] := (r.val : ℤ_[p])

@[simp] theorem toZMod_rep (r : ZMod p) : PadicInt.toZMod (rep r) = r := by
  simp [rep]

theorem split_ball (r : ZMod p) (S : Multiset ℤ_[p]) :
    ∃ I O : Multiset ℤ_[p], I.card = (S.map PadicInt.toZMod).count r ∧
      I.card + O.card = S.card ∧ (∀ a ∈ O, PadicInt.toZMod a ≠ r) ∧
      (rootPoly S).comp (C (rep r) + C (p : ℤ_[p]) * X) =
        C ((p : ℤ_[p]) ^ I.card) * (rootPoly I * outer (rep r) (p : ℤ_[p]) O) := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | cons a S ih =>
    obtain ⟨I, O, h1, h2, h3, h4⟩ := ih
    by_cases h : PadicInt.toZMod a = r
    · have hd : (p : ℤ_[p]) ∣ a - rep r := by
        rw [← toZMod_eq_zero, map_sub, h, toZMod_rep, sub_self]
      obtain ⟨b, hb⟩ := hd
      have ha : a = rep r + p * b := by rw [← hb]; ring
      refine ⟨b ::ₘ I, O, ?_, ?_, h3, ?_⟩
      · rw [Multiset.map_cons, h, Multiset.count_cons_self, Multiset.card_cons, h1]
      · simp only [Multiset.card_cons]; omega
      · rw [rootPoly_cons, mul_comp, h4, rootPoly_cons, Multiset.card_cons, ha, sub_comp,
          X_comp, C_comp]
        simp only [map_add, map_mul, map_pow, pow_succ]
        ring
    · refine ⟨I, a ::ₘ O, ?_, ?_, ?_, ?_⟩
      · rw [Multiset.map_cons, Multiset.count_cons_of_ne (Ne.symm h), h1]
      · simp only [Multiset.card_cons]; omega
      · intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact h
        · exact h3 x hx
      · rw [rootPoly_cons, mul_comp, h4, outer_cons]
        simp only [sub_comp, X_comp, C_comp, map_sub]
        ring

/-- The reduction of `U` modulo `p` is a nonzero constant. -/
def UnitConst (U : ℤ_[p][X]) : Prop := ∃ u : ZMod p, u ≠ 0 ∧ U.map PadicInt.toZMod = C u

theorem UnitConst.mul {U V : ℤ_[p][X]} (hU : UnitConst U) (hV : UnitConst V) :
    UnitConst (U * V) := by
  obtain ⟨u, hu, eu⟩ := hU
  obtain ⟨v, hv, ev⟩ := hV
  exact ⟨u * v, mul_ne_zero hu hv, by rw [Polynomial.map_mul, eu, ev, C_mul]⟩

theorem UnitConst.comp {U : ℤ_[p][X]} (hU : UnitConst U) (r : ℤ_[p]) :
    UnitConst (U.comp (C r + C (p : ℤ_[p]) * X)) := by
  obtain ⟨u, hu, eu⟩ := hU
  exact ⟨u, hu, by rw [Polynomial.map_comp, eu, C_comp]⟩

theorem outer_unitConst (r : ZMod p) {O : Multiset ℤ_[p]}
    (h : ∀ a ∈ O, PadicInt.toZMod a ≠ r) :
    UnitConst (outer (rep r) (p : ℤ_[p]) O) := by
  induction O using Multiset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | cons a O ih =>
    rw [outer_cons]
    refine UnitConst.mul ⟨r - PadicInt.toZMod a, ?_, ?_⟩
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))
    · exact sub_ne_zero.mpr (Ne.symm (h a (Multiset.mem_cons_self a O)))
    · simp

/-- If the constant is divisible by `p`, both multisets have the same residues. -/
theorem residues_eq {S T : Multiset ℤ_[p]} {U W : ℤ_[p][X]} {c : ℤ_[p]}
    (hU : UnitConst U) (hW : UnitConst W) (hc : (p : ℤ_[p]) ∣ c)
    (h : rootPoly S * U - rootPoly T * W = C c) :
    S.map PadicInt.toZMod = T.map PadicInt.toZMod := by
  obtain ⟨u, hu, eu⟩ := hU
  obtain ⟨w, hw, ew⟩ := hW
  have e := congrArg (Polynomial.map PadicInt.toZMod) h
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, eu, ew, rootPoly_map,
    rootPoly_map, map_C, toZMod_eq_zero.mpr hc, C_0, sub_eq_zero] at e
  have hl := congrArg leadingCoeff e
  rw [leadingCoeff_mul, leadingCoeff_mul, (rootPoly_monic _).leadingCoeff,
    (rootPoly_monic _).leadingCoeff, leadingCoeff_C, leadingCoeff_C, one_mul, one_mul] at hl
  subst hl
  exact rootPoly_inj (mul_right_cancel₀ (C_ne_zero.mpr hu) e)

/-- One step down the tree, with explicit cofactors. -/
theorem descend {S T : Multiset ℤ_[p]} {U W : ℤ_[p][X]} {c : ℤ_[p]}
    (hU : UnitConst U) (hW : UnitConst W) (hc0 : c ≠ 0) (hc : (p : ℤ_[p]) ∣ c)
    (h : rootPoly S * U - rootPoly T * W = C c) (hST : S.card = T.card) (r : ZMod p) :
    ∃ I J O Q : Multiset ℤ_[p], ∃ c' : ℤ_[p],
      I.card = (S.map PadicInt.toZMod).count r ∧ J.card = I.card ∧
      I.card + O.card = S.card ∧ O.card = Q.card ∧
      (∀ a ∈ O, PadicInt.toZMod a ≠ r) ∧ (∀ a ∈ Q, PadicInt.toZMod a ≠ r) ∧
      c' ≠ 0 ∧ c.valuation = I.card + c'.valuation ∧
      rootPoly I * (outer (rep r) p O * U.comp (C (rep r) + C (p : ℤ_[p]) * X)) -
        rootPoly J * (outer (rep r) p Q * W.comp (C (rep r) + C (p : ℤ_[p]) * X)) = C c' := by
  obtain ⟨I, O, i1, i2, i3, i4⟩ := split_ball r S
  obtain ⟨J, Q, j1, j2, j3, j4⟩ := split_ball r T
  have hIJ : J.card = I.card := by rw [i1, j1, residues_eq hU hW hc h]
  set G := rootPoly I * (outer (rep r) p O * U.comp (C (rep r) + C (p : ℤ_[p]) * X)) -
        rootPoly J * (outer (rep r) p Q * W.comp (C (rep r) + C (p : ℤ_[p]) * X)) with hG
  have e : C ((p : ℤ_[p]) ^ I.card) * G = C c := by
    have e := congrArg (fun f => f.comp (C (rep r) + C (p : ℤ_[p]) * X)) h
    simp only [sub_comp, mul_comp, C_comp] at e
    rw [i4, j4, hIJ] at e
    rw [← e, hG]
    ring
  have hpn : (p : ℤ_[p]) ^ I.card ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have h0 : c = (p : ℤ_[p]) ^ I.card * G.coeff 0 := by
    have := congrArg (fun f => f.coeff 0) e
    rw [coeff_C_mul, coeff_C_zero] at this
    exact this.symm
  have hGC : G = C (G.coeff 0) := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hpn)
    rw [e, ← C_mul, ← h0]
  have hne : G.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h0
    exact hc0 h0
  refine ⟨I, J, O, Q, G.coeff 0, i1, hIJ, i2, by omega, i3, j3, hne, ?_, hGC⟩
  conv_lhs => rw [h0]
  exact PadicInt.valuation_p_pow_mul _ _ hne

theorem p_dvd_of_valuation {c : ℤ_[p]} (h : 1 ≤ c.valuation) : (p : ℤ_[p]) ∣ c := by
  by_cases h0 : c = 0
  · simp [h0]
  · rw [PadicInt.unitCoeff_spec h0]
    exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _

theorem toZMod_ne_zero_of_valuation {c : ℤ_[p]} (h0 : c ≠ 0) (h : c.valuation = 0) :
    PadicInt.toZMod c ≠ 0 := by
  intro hz
  obtain ⟨d, rfl⟩ := toZMod_eq_zero.mp hz
  have hd : d ≠ 0 := right_ne_zero_of_mul h0
  have := PadicInt.valuation_p_pow_mul 1 d hd
  rw [pow_one, h] at this
  omega

/-- Two multisets of `m` roots in a ball, with remaining valuation `ν`. -/
def Node (p : ℕ) [Fact p.Prime] (m ν : ℕ) : Prop :=
  ∃ S T : Multiset ℤ_[p], ∃ U W : ℤ_[p][X], ∃ c : ℤ_[p], S.card = m ∧ T.card = m ∧
    UnitConst U ∧ UnitConst W ∧ c ≠ 0 ∧ c.valuation = ν ∧
    rootPoly S * U - rootPoly T * W = C c

theorem sum_count (S : Multiset (ZMod p)) : ∑ r, S.count r = S.card :=
  Multiset.sum_count_eq_card fun _ _ => Finset.mem_univ _

/-- If the remaining valuation is positive, the occupancies of the child balls add up to `m`, and
each child is a node whose remaining valuation is smaller by its occupancy. -/
theorem Node.step {m ν : ℕ} (h : Node p m ν) (hν : 1 ≤ ν) :
    ∃ n : ZMod p → ℕ, ∑ r, n r = m ∧ ∀ r, n r ≤ ν ∧ Node p (n r) (ν - n r) := by
  obtain ⟨S, T, U, W, c, hS, hT, hU, hW, hc, hv, e⟩ := h
  refine ⟨fun r => (S.map PadicInt.toZMod).count r, ?_, fun r => ?_⟩
  · rw [sum_count, Multiset.card_map, hS]
  · obtain ⟨I, J, O, Q, c', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      descend hU hW hc (p_dvd_of_valuation (by omega)) e (by omega) r
    beta_reduce
    rw [← h1]
    exact ⟨by omega, I, J, _, _, c', rfl, h2, (outer_unitConst r h5).mul (hU.comp _),
      (outer_unitConst r h6).mul (hW.comp _), h7, by omega, h9⟩

/-- Reduction of the defining identity when the constant is a unit. -/
theorem terminal_data {S T : Multiset ℤ_[p]} {U W : ℤ_[p][X]} {c : ℤ_[p]} {m : ℕ}
    (hm : 1 ≤ m) (hS : S.card = m) (hT : T.card = m) (hU : UnitConst U) (hW : UnitConst W)
    (hc : c ≠ 0) (hv : c.valuation = 0) (e : rootPoly S * U - rootPoly T * W = C c) :
    ∃ c' : ZMod p, c' ≠ 0 ∧
      rootPoly (S.map PadicInt.toZMod) - rootPoly (T.map PadicInt.toZMod) = C c' := by
  obtain ⟨u, hu, eu⟩ := hU
  obtain ⟨w, hw, ew⟩ := hW
  have e := congrArg (Polynomial.map PadicInt.toZMod) e
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, eu, ew, rootPoly_map,
    rootPoly_map, map_C] at e
  have huw : u = w := by
    have := congrArg (fun f => f.coeff m) e
    have m1 := (rootPoly_monic (S.map PadicInt.toZMod)).coeff_natDegree
    have m2 := (rootPoly_monic (T.map PadicInt.toZMod)).coeff_natDegree
    rw [rootPoly_natDegree, Multiset.card_map, hS] at m1
    rw [rootPoly_natDegree, Multiset.card_map, hT] at m2
    simp only [coeff_sub, coeff_mul_C, m1, m2, one_mul, coeff_C,
      ite_eq_right (show m ≠ 0 by omega)] at this
    exact sub_eq_zero.mp this
  subst huw
  refine ⟨PadicInt.toZMod c * u⁻¹,
    mul_ne_zero (toZMod_ne_zero_of_valuation hc hv) (inv_ne_zero hu), ?_⟩
  rw [C_mul, ← e, ← sub_mul, mul_assoc, ← C_mul, mul_inv_cancel₀ hu, C_1, mul_one]

/-- A terminal node whose size is prime to `p` has size less than `p`. -/
theorem Node.terminal_lt {m : ℕ} (h : Node p m 0) (hpm : ¬ p ∣ m) : m < p := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 => hpm (h0 ▸ dvd_zero p)
  obtain ⟨S', T', U, W, c', hS', hT', hU, hW, hc', hv, e'⟩ := h
  obtain ⟨c, hc, e⟩ := terminal_data hm hS' hT' hU hW hc' hv e'
  have hS : (S'.map PadicInt.toZMod).card = m := by rw [Multiset.card_map, hS']
  have hT : (T'.map PadicInt.toZMod).card = m := by rw [Multiset.card_map, hT']
  generalize S'.map PadicInt.toZMod = S at *
  generalize T'.map PadicInt.toZMod = T at *
  have hd : derivative (rootPoly S) = derivative (rootPoly T) := by
    rw [← sub_eq_zero, ← derivative_sub, e, derivative_C]
  have hdeg : (derivative (rootPoly S)).natDegree ≤ m - 1 := by
    refine (natDegree_derivative_le _).trans ?_
    rw [rootPoly_natDegree, hS]
  have hne : derivative (rootPoly S) ≠ 0 := by
    intro hz
    have := congrArg (fun f => f.coeff (m - 1)) hz
    have m1 := (rootPoly_monic S).coeff_natDegree
    rw [rootPoly_natDegree, hS] at m1
    simp only [coeff_derivative, coeff_zero] at this
    rw [show m - 1 + 1 = m by omega, m1, one_mul] at this
    apply hpm
    rw [← ZMod.natCast_eq_zero_iff]
    rw [← this]
    push_cast [Nat.cast_sub hm]
    ring
  have hroots : ∀ (A : Multiset (ZMod p)) (s : ZMod p),
      (rootPoly A).rootMultiplicity s = A.count s := by
    intro A s
    rw [← count_roots, rootPoly, roots_multiset_prod_X_sub_C]
  have key : ∀ s : ZMod p, S.count s + T.count s ≤
      (derivative (rootPoly S)).rootMultiplicity s + 1 := by
    intro s
    have a1 := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero
      (rootPoly S) s hne
    have a2 := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero
      (rootPoly T) s (hd ▸ hne)
    rw [hroots] at a1 a2
    rw [← hd] at a2
    have hdis : S.count s = 0 ∨ T.count s = 0 := by
      by_contra hcon
      push Not at hcon
      have b1 := rootPoly_eval_mem (Multiset.count_ne_zero.mp hcon.1)
      have b2 := rootPoly_eval_mem (Multiset.count_ne_zero.mp hcon.2)
      have := congrArg (Polynomial.eval s) e
      rw [eval_sub, b1, b2, eval_C, sub_zero] at this
      exact hc this.symm
    omega
  have hsum : ∑ s : ZMod p, (derivative (rootPoly S)).rootMultiplicity s ≤ m - 1 := by
    simp only [← count_roots]
    rw [sum_count]
    exact (card_roots' _).trans hdeg
  have htot := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => key s
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_count, sum_count, hS, hT] at htot
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one] at htot
  omega

end PteEleven

module

public import HomotopyTypes.Words
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section

/-!
# The local gadget

There are twelve auxiliary vertices: four special ones, and one for each color. At a set of the
list with incoming color `c` and outgoing color `d`, certain pairs of auxiliary vertices are live
and certain triangles are present. The relations of the triangles express all live pairs through
`z = [a, c]` and `x = [b, c]`, and give `[b, d] = 2 x - θ z`.
-/

namespace HomotopyTypes

/-- The auxiliary vertices. -/
inductive Aux
  | a | b | p | q
  | col (c : Color)
  deriving DecidableEq, Fintype

/-- The number of a color. -/
def Color.code : Color → ℕ
  | .junction t z => 2 * t.1 + z.1
  | .short i => 6 + i.1

/-- The position of an auxiliary vertex in the order. -/
def Aux.rank : Aux → ℕ
  | .a => 0
  | .b => 1
  | .p => 2
  | .q => 3
  | .col c => 4 + c.code

theorem Aux.rank_injective : Function.Injective Aux.rank := by
  have : ∀ x y : Aux, x.rank = y.rank → x = y := by decide
  exact fun x y => this x y

theorem Aux.rank_lt (x : Aux) : x.rank < 12 := by revert x; decide

instance : LinearOrder Aux := LinearOrder.lift' Aux.rank Aux.rank_injective

theorem Aux.card : Fintype.card Aux = 12 := by decide

open Aux

/-- The live pairs, in one of the two orientations. `θ` is the digit. The pair `[b, d]` is not live
at the last set of an interval. -/
def Live (c d : Color) (θ : ℤ) (last : Prop) : Aux → Aux → Prop
  | .a, .col k => k = c ∨ k = d
  | .a, .p => θ = 1
  | .q, .p => θ = 1
  | .b, .col k => k = c ∨ (k = d ∧ ¬ last)
  | .b, .p => True
  | .q, .col k => k = c ∨ k = d
  | .p, .col k => k = d
  | _, _ => False

/-- The coefficients of the pairs, in one of the two orientations. -/
def half (c d : Color) (θ X : ℤ) : Aux → Aux → ℤ
  | .a, .col k => if k = c ∨ k = d then 1 else 0
  | .a, .p => θ
  | .q, .p => θ
  | .b, .col k => if k = c then X else if k = d then 2 * X - θ else 0
  | .b, .p => X
  | .q, .col k => if k = c ∨ k = d then X else 0
  | .p, .col k => if k = d then X - θ else 0
  | _, _ => 0

/-- The antisymmetric table of coefficients. -/
def coef (c d : Color) (θ X : ℤ) (x y : Aux) : ℤ := half c d θ X x y - half c d θ X y x

/-- The triangles. -/
inductive Tri (c d : Color) (θ : ℤ) (first : Prop) : Aux → Aux → Aux → Prop
  | acd : Tri c d θ first .a (.col c) (.col d)
  | bcp : Tri c d θ first .b (.col c) .p
  | bqc : Tri c d θ first .b .q (.col c)
  | qcd : Tri c d θ first .q (.col c) (.col d)
  | bpd : Tri c d θ first .b .p (.col d)
  | qpd : Tri c d θ first .q .p (.col d)
  | acp (h : θ = 1) : Tri c d θ first .a (.col c) .p
  | aqp (h : θ = 1) : Tri c d θ first .a .q .p
  | abc (h : first) : Tri c d θ first .a .b (.col c)

theorem Tri.ne {c d : Color} {θ : ℤ} {first : Prop} {x y z : Aux} (h : Tri c d θ first x y z)
    (hcd : c ≠ d) : x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  cases h <;> simp [hcd]

theorem Live.ne {c d : Color} {θ : ℤ} {last : Prop} {x y : Aux} (h : Live c d θ last x y) :
    x ≠ y := by
  rintro rfl; cases x <;> exact h

theorem Live.asymm {c d : Color} {θ : ℤ} {last : Prop} {x y : Aux} (h : Live c d θ last x y) :
    ¬ Live c d θ last y x := by
  intro h'; cases x <;> cases y <;> first | exact h | exact h'

/-- The table satisfies the relations of the triangles, up to the condition at the last set. -/
theorem coef_tri {c d : Color} {θ X : ℤ} {first : Prop} {x y z : Aux} (hcd : c ≠ d)
    (hX : first → X = 1) (h : Tri c d θ first x y z) :
    coef c d θ X x y + coef c d θ X y z + coef c d θ X z x = 0 := by
  have hdc := hcd.symm
  cases h <;> simp [coef, half, hcd, hdc]
  · ring
  · omega
  · have := hX ‹_›; omega

/-- A pair that is not live has coefficient zero, except for the pair `[b, d]` at the last set. -/
theorem coef_dead {c d : Color} {θ X : ℤ} {last : Prop} {x y : Aux} (hθ : θ = 0 ∨ θ = 1)
    (h1 : ¬ Live c d θ last x y) (h2 : ¬ Live c d θ last y x) :
    coef c d θ X x y = 0 ∨ (last ∧ (coef c d θ X x y = 2 * X - θ ∨
      coef c d θ X x y = -(2 * X - θ))) := by
  have h0 : ∀ x y, ¬ Live c d θ last x y → half c d θ X x y = 0 ∨
      (last ∧ half c d θ X x y = 2 * X - θ ∧ ∃ k, x = .b ∧ y = .col k) := by
    intro x y h
    have ht : ¬ θ = 1 → θ = 0 := fun h => by omega
    cases x with
    | a => cases y with
      | p => exact Or.inl (ht h)
      | col k => left; simp only [Live] at h; simp only [half]; rw [ite_eq_right h]
      | _ => exact Or.inl rfl
    | b => cases y with
      | p => exact absurd trivial h
      | col k =>
        simp only [Live, not_or, not_and, not_not] at h
        simp only [half]
        by_cases hk : k = d
        · right; exact ⟨h.2 hk, by rw [ite_eq_right h.1, ite_eq_left hk], k, by trivial, by trivial⟩
        · left; rw [ite_eq_right h.1, ite_eq_right hk]
      | _ => exact Or.inl rfl
    | p => cases y with
      | col k => left; simp only [Live] at h; simp only [half]; rw [ite_eq_right h]
      | _ => exact Or.inl rfl
    | q => cases y with
      | p => exact Or.inl (ht h)
      | col k => left; simp only [Live] at h; simp only [half]; rw [ite_eq_right h]
      | _ => exact Or.inl rfl
    | col k => cases y <;> exact Or.inl rfl
  unfold coef
  rcases h0 _ _ h1 with e1 | ⟨l, e1, k, rfl, rfl⟩ <;> rcases h0 _ _ h2 with e2 | ⟨l', e2, k', e3, e4⟩
  · left; omega
  · right; exact ⟨l', Or.inr (by omega)⟩
  · right; exact ⟨l, Or.inl (by omega)⟩
  · simp at e3

/-- All pairs are determined by `z` and `x`. -/
theorem solve_local {H : Type} [AddCommGroup H] {c d : Color} {θ X e : ℤ} {first last : Prop}
    (hθ : θ = 0 ∨ θ = 1) (hcd : c ≠ d) (G : Aux → Aux → H) (hG : ∀ x y, G y x = -G x y)
    (hdead : ∀ x y, ¬ Live c d θ last x y → ¬ Live c d θ last y x → G x y = 0)
    (htri : ∀ x y z, Tri c d θ first x y z → G x y + G y z + G z x = 0) {ζ : H}
    (hz : G .a (.col c) = e • ζ) (hx : G .b (.col c) = (e * X) • ζ) :
    (∀ x y, Live c d θ last x y → G x y = (e * coef c d θ X x y) • ζ) ∧
      G .b (.col d) = (e * (2 * X - θ)) • ζ := by
  have hdc := hcd.symm
  have solve : ∀ {x y z : Aux}, Tri c d θ first x y z → G z x = -G x y - G y z := by
    intro x y z h
    have := htri x y z h
    rw [add_eq_zero_iff_neg_eq] at this
    rw [← this]; abel
  have dcd : G (.col c) (.col d) = 0 := hdead _ _ (by simp [Live]) (by simp [Live])
  have dcp : G (.col c) .p = 0 := hdead _ _ (by simp [Live]) (by simp [Live, hcd])
  have dbq : G .b .q = 0 := hdead _ _ (by simp [Live]) (by simp [Live])
  have daq : G .a .q = 0 := hdead _ _ (by simp [Live]) (by simp [Live])
  have ead : G .a (.col d) = e • ζ := by
    rw [hG, solve Tri.acd, dcd, hz]; abel
  have ebp : G .b .p = (e * X) • ζ := by
    rw [hG, solve Tri.bcp, dcp, hx]; abel
  have eqc : G .q (.col c) = (e * X) • ζ := by
    have h := solve Tri.bqc
    rw [dbq, hG, hx] at h
    have : G .q (.col c) = (e * X) • ζ := by
      have := congrArg Neg.neg h
      simpa using this.symm
    exact this
  have eqd : G .q (.col d) = (e * X) • ζ := by
    rw [hG, solve Tri.qcd, dcd, eqc]; abel
  have eqp : G .q .p = (e * θ) • ζ ∧ (θ = 1 → G .a .p = (e * θ) • ζ) := by
    rcases hθ with rfl | rfl
    · refine ⟨?_, fun h => absurd h (by norm_num)⟩
      rw [hdead _ _ (by simp [Live]) (by simp [Live])]; simp
    · have eap : G .a .p = (e * 1) • ζ := by
        rw [hG, solve (Tri.acp rfl), dcp, hz, mul_one]; abel
      refine ⟨?_, fun _ => eap⟩
      have h := solve (Tri.aqp rfl)
      rw [daq, hG, eap] at h
      have := congrArg Neg.neg h
      simpa using this.symm
  have epd : G .p (.col d) = (e * (X - θ)) • ζ := by
    have h := solve Tri.qpd
    rw [hG .q, eqd, eqp.1] at h
    have : G .p (.col d) = (e * X) • ζ - (e * θ) • ζ := by
      rw [eq_sub_iff_add_eq]
      have h' := congrArg Neg.neg h
      simp only [neg_neg, neg_sub, sub_neg_eq_add] at h'
      rw [h']
    rw [this, ← sub_smul]; congr 1; ring
  have ebd : G .b (.col d) = (e * (2 * X - θ)) • ζ := by
    rw [hG, solve Tri.bpd, ebp, epd, ← neg_smul, ← sub_smul,
      ← neg_smul]
    congr 1; ring
  refine ⟨?_, ebd⟩
  intro x y h
  cases x <;> cases y <;> simp only [Live] at h
  · rw [eqp.2 h]; simp [coef, half]
  · rcases h with rfl | rfl
    · rw [hz]; simp [coef, half]
    · rw [ead]; simp [coef, half]
  · rw [ebp]; simp [coef, half]
  · rcases h with rfl | ⟨rfl, -⟩
    · rw [hx]; simp [coef, half]
    · rw [ebd]; simp [coef, half, hdc]
  · subst h; rw [epd]; simp [coef, half]
  · rw [eqp.1]; simp [coef, half]
  · rcases h with rfl | rfl
    · rw [eqc]; simp [coef, half]
    · rw [eqd]; simp [coef, half]

/-- Binary digits: every `m` with `1 ≤ m ≤ 2 ^ l` is reached from `1` in `l` steps of the form
`X ↦ 2 X` or `X ↦ 2 X - 1`. -/
theorem exists_digits (l : ℕ) : ∀ m : ℤ, 1 ≤ m → m ≤ 2 ^ l →
    ∃ X : ℕ → ℤ, X 0 = 1 ∧ X l = m ∧ ∀ t < l, 2 * X t - X (t + 1) = 0 ∨ 2 * X t - X (t + 1) = 1 := by
  induction l with
  | zero => intro m h1 h2; simp only [pow_zero] at h2; exact ⟨fun _ => 1, rfl, le_antisymm h1 h2, by omega⟩
  | succ l ih =>
    intro m h1 h2
    rw [pow_succ] at h2
    obtain ⟨X, x0, xl, hX⟩ := ih ((m + 1) / 2) (by omega) (by omega)
    refine ⟨fun t => if t ≤ l then X t else m, by simp [x0], by simp, ?_⟩
    intro t ht
    rcases Nat.lt_or_ge t l with h | h
    · simp only [show t ≤ l by omega, show t + 1 ≤ l by omega, ite_true]; exact hX t h
    · obtain rfl : t = l := by omega
      simp only [le_refl, ite_true, show ¬ (t + 1 ≤ t) by omega, ite_false, xl]
      omega

end HomotopyTypes

import Assembly
import Mathlib.Tactic

/-! A fixed-order family distinguished by exponent. -/
namespace OB.OrderTypes
variable {p a : ℕ}

abbrev G (p : ℕ) {a : ℕ} (i : Fin a) :=
  ZMod (p ^ (a-i.val)) × (Fin i.val → ZMod p)

theorem size [NeZero p] (i : Fin a) : Fintype.card (G p i) = p ^ a := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,ZMod.card,
    ← pow_add, Nat.sub_add_cancel i.isLt.le]

theorem kills (p : ℕ) (i : Fin a) (x : G p i) : p ^ (a-i.val) • x = 0 := by
  apply Prod.ext
  · change p ^ (a-i.val) • x.1 = 0
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  · funext j
    change p ^ (a-i.val) • x.2 j = 0
    have h : p ∣ p ^ (a-i.val) := dvd_pow_self p (by omega)
    rw [nsmul_eq_mul,(ZMod.natCast_eq_zero_iff _ _).mpr h,zero_mul]

theorem mono (hp : 1 < p) {i j : Fin a} (e : G p i ≃+ G p j) : i.val ≤ j.val := by
  let x : G p j := (1,0)
  have h := congrArg e (kills p i (e.symm x))
  rw [map_nsmul,e.apply_symm_apply,map_zero] at h
  have k : p ^ (a-i.val) • (1 : ZMod (p ^ (a-j.val))) = 0 := congrArg Prod.fst h
  rw [nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff,Nat.pow_dvd_pow_iff_le_right hp] at k
  omega

theorem distinguish (hp : 1 < p) (i j : Fin a) (e : Nonempty (G p i ≃+ G p j)) : i = j := by
  obtain ⟨f⟩ := e
  exact Fin.ext (Nat.le_antisymm (mono hp f) (mono hp f.symm))

/-- The finite-list assertion in Theorem 1 restricted to nonempty lists. -/
def AllLists := ∀ (J : Type) [Fintype J] [Nonempty J] (A : J → Type)
  [∀ j, AddCommGroup (A j)] [∀ j, Finite (A j)], ∃ n, Realizes n A

/-- The dependence on the geometric existence result is explicit. -/
theorem same_order (lists : AllLists) (hp : 1 < p) (ha : 0 < a) :
    ∃ (n : ℕ) (A : Fin a → Type) (_ : ∀ i, AddCommGroup (A i)), Realizes n A ∧
      (∀ i, Nat.card (A i) = p^a) ∧ (∀ i j, Nonempty (A i ≃+ A j) → i = j) := by
  let : NeZero p := ⟨by omega⟩
  let : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  obtain ⟨n,h⟩ := lists (Fin a) (G p)
  refine ⟨n,G p,inferInstance,h,fun i => ?_,distinguish hp⟩
  rw [Nat.card_eq_fintype_card,size]

theorem from_layout (v : VSix) : AllLists :=
  fun _ _ _ A _ _ => V_from_layout v A
end OB.OrderTypes
#print axioms OB.OrderTypes.size
#print axioms OB.OrderTypes.kills
#print axioms OB.OrderTypes.mono
#print axioms OB.OrderTypes.distinguish
#print axioms OB.OrderTypes.same_order
#print axioms OB.OrderTypes.from_layout

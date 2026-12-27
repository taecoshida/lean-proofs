import TwoColumns
import NineCards
import Replacement

/-! One triangle exchange, the same proper integral homology deck, even the
same whole order, and two different isomorphism types. -/
namespace NineDeck
open OB Finset
noncomputable section

def cyclic : Case1.X.H univ ≃+ ZMod 4 :=
  Case1.F.homology.trans (AddEquiv.piUnique (fun _ : Unit => ZMod 4))

def elementary : Case2.X.H univ ≃+ Klein :=
  Case2.F.homology.trans twoCopies

theorem same_deck : Deck Case1.X Case2.X :=
  deck_of_match (Case1.F.indep (by decide)) (Case2.F.indep (by decide))
    (Case1.F.detect Case1.visible) (Case2.F.detect Case2.visible) To2.correspondence

theorem equal_order : Nat.card (Case1.X.H univ) = 4 ∧ Nat.card (Case2.X.H univ) = 4 := by
  rw [Nat.card_congr cyclic.toEquiv,Nat.card_congr elementary.toEquiv,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card,ZMod.card]
  exact ⟨rfl,rfl⟩

theorem nonisomorphic : ¬Nonempty (Case1.X.H univ ≃+ Case2.X.H univ) := by
  rintro ⟨e⟩
  exact distinct_types ⟨cyclic.symm.trans (e.trans elementary)⟩

theorem fixed_order_exchange :
    Case1.X.QTree ∧ Case2.X.QTree ∧
    common.card = 27 ∧ ({2,3,8} : Finset V) ∉ common ∧ ({1,3,8} : Finset V) ∉ common ∧
    triangles Case1.X = insert {2,3,8} common ∧
    triangles Case2.X = insert {1,3,8} common ∧
    Nonempty (Case1.X.H univ ≃+ ZMod 4) ∧
    Nonempty (Case2.X.H univ ≃+ (ZMod 2 × ZMod 2)) ∧
    Nat.card (Case1.X.H univ) = 4 ∧ Nat.card (Case2.X.H univ) = 4 ∧
    ¬Nonempty (Case1.X.H univ ≃+ Case2.X.H univ) ∧
    (∀ S : Finset V, S ≠ univ → Module.IsTorsionFree ℤ (Case1.X.H S) ∧
      Module.IsTorsionFree ℤ (Case2.X.H S)) ∧ Deck Case1.X Case2.X ∧
    ∃ S : Cards V, S.val.card = 3 ∧ ¬Nonempty (Case1.X.H S.val ≃+ Case2.X.H S.val) := by
  have a := Case1.F.tree (by decide)
  have b := Case2.F.tree (by decide)
  obtain ⟨hc,hx,hy,h1,h2⟩ := one_exchange
  exact ⟨Case1.X.rational a,Case2.X.rational b,hc,hx,hy,h1,h2,⟨cyclic⟩,⟨elementary⟩,
    equal_order.1,equal_order.2,nonisomorphic,
    fun _ hs => ⟨Case1.X.free_card (Case1.F.detect Case1.visible) hs,
      Case2.X.free_card (Case2.F.detect Case2.visible) hs⟩,same_deck,labelled_difference a b⟩
end
end NineDeck
#print axioms NineDeck.cyclic
#print axioms NineDeck.elementary
#print axioms NineDeck.same_deck
#print axioms NineDeck.equal_order
#print axioms NineDeck.nonisomorphic
#print axioms NineDeck.fixed_order_exchange

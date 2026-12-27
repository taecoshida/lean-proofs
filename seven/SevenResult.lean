import CheckedMatrices
import SubsetPermutation

/-! A seven-vertex common proper deck with two different whole homology groups. -/
namespace SevenDeck
open OB Finset
noncomputable section

theorem same_deck : Deck Case1.X Case2.X :=
  deck_of_match (Case1.F.indep (by decide)) (Case2.F.indep (by decide))
    (Case1.F.detect Case1.visible) (Case2.F.detect Case2.visible) correspondence

theorem explicit_pair :
    Case1.X.QTree ∧ Case2.X.QTree ∧
    Nonempty (Case1.X.H univ ≃+ ZMod 1) ∧ Nonempty (Case2.X.H univ ≃+ ZMod 2) ∧
    (∀ S : Finset V, S ≠ univ → Module.IsTorsionFree ℤ (Case1.X.H S) ∧
      Module.IsTorsionFree ℤ (Case2.X.H S)) ∧ Deck Case1.X Case2.X :=
  ⟨Case1.X.rational (Case1.F.tree (by decide)),Case2.X.rational (Case2.F.tree (by decide)),
    ⟨Case1.F.homology.trans (AddEquiv.piUnique (fun _ : Unit => ZMod 1))⟩,
    ⟨Case2.F.homology.trans (AddEquiv.piUnique (fun _ : Unit => ZMod 2))⟩,
    fun _ hs => ⟨Case1.X.free_card (Case1.F.detect Case1.visible) hs,
      Case2.X.free_card (Case2.F.detect Case2.visible) hs⟩,same_deck⟩

theorem identical (X : Complex V T) : Match X X :=
  ⟨Equiv.refl _,fun _ => ⟨rfl,Equiv.refl _,fun _ => Iff.rfl⟩⟩

theorem reverse {X Y : Complex V T} (h : Match X Y) : Match Y X := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.symm,fun s => ?_⟩
  have k := he (e.symm s)
  rw [e.apply_symm_apply] at k
  obtain ⟨hc,p,hp⟩ := k
  refine ⟨hc.symm,p.symm,fun i => ?_⟩
  simpa using (hp (p.symm i)).symm

def family (i : Fin 2) : Complex V T := if i = 0 then Case1.X else Case2.X

theorem layout : Layout 7 (fun i : Fin 2 => fun _ : Unit => i.val + 1) := by
  have exist (i : Fin 2) : ∃ F : Cut (family i) (fun _ : Unit => i.val + 1), F.Readable := by
    fin_cases i
    · exact ⟨Case1.F,Case1.visible⟩
    · exact ⟨Case2.F,Case2.visible⟩
  choose F hF using exist
  refine ⟨V,T,inferInstance,inferInstance,inferInstance,family,F,Fintype.card_fin _,by decide,hF,?_⟩
  intro i j
  unfold family
  split <;> split
  · exact identical _
  · exact correspondence
  · exact reverse correspondence
  · exact identical _

theorem realizes : Realizes 7 (fun i : Fin 2 => ZMod (i.val + 1)) :=
  realize (fun _ _ => Nat.succ_pos _) layout _ (fun i =>
    ⟨AddEquiv.piUnique (fun _ : Unit => ZMod (i.val+1))⟩)

theorem two_orders : Many 7 2 := by
  refine ⟨fun i => ZMod (i.val+1),inferInstance,realizes,?_⟩
  rintro i j ⟨e⟩
  have he : Fintype.card (ZMod (i.val+1)) = Fintype.card (ZMod (j.val+1)) :=
    Fintype.card_congr e.toEquiv
  rw [ZMod.card,ZMod.card] at he
  exact Fin.ext (Nat.succ.inj he)
end
end SevenDeck
#print axioms SevenDeck.same_deck
#print axioms SevenDeck.explicit_pair
#print axioms SevenDeck.layout
#print axioms SevenDeck.realizes
#print axioms SevenDeck.two_orders

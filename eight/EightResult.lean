import EightChecks
import EightCards

/-! Four rational 2-trees with the same proper integral homology deck. -/
namespace EightDeck
open OB Finset
noncomputable section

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

theorem chain {X Y Z : Complex V T} (h : Match X Y) (k : Match Y Z) : Match X Z := by
  obtain ⟨e,he⟩ := h
  obtain ⟨g,hg⟩ := k
  refine ⟨e.trans g,fun s => ?_⟩
  obtain ⟨hc,p,hp⟩ := he s
  obtain ⟨hd,q,hq⟩ := hg (e s)
  exact ⟨hc.trans hd,p.trans q,fun i => (hp i).trans (hq (p i))⟩

def family (i : Fin 4) : Complex V T := ![Case1.X,Case2.X,Case3.X,Case4.X] i

theorem based (i : Fin 4) : Match Case1.X (family i) := by
  fin_cases i
  · exact identical _
  · exact To2.correspondence
  · exact To3.correspondence
  · exact To4.correspondence

theorem data (i : Fin 4) : ∃ F : Cut (family i) (fun _ : Unit => i.val + 1), F.Readable := by
  fin_cases i
  · exact ⟨Case1.F,Case1.visible⟩
  · exact ⟨Case2.F,Case2.visible⟩
  · exact ⟨Case3.F,Case3.visible⟩
  · exact ⟨Case4.F,Case4.visible⟩

theorem layout : Layout 8 (fun i : Fin 4 => fun _ : Unit => i.val + 1) := by
  choose F hF using data
  exact ⟨V,T,inferInstance,inferInstance,inferInstance,family,F,Fintype.card_fin _,by decide,hF,
    fun i j => chain (reverse (based i)) (based j)⟩

theorem explicit_family :
    (∀ i, (family i).QTree) ∧
    (∀ i, Nonempty ((family i).H univ ≃+ ZMod (i.val + 1))) ∧
    (∀ i (S : Finset V), S ≠ univ → Module.IsTorsionFree ℤ ((family i).H S)) ∧
    (∀ i j, Deck (family i) (family j)) := by
  choose F hF using data
  exact ⟨fun i => (family i).rational ((F i).tree (fun _ => Nat.succ_pos _)),
    fun i => ⟨(F i).homology.trans (AddEquiv.piUnique (fun _ : Unit => ZMod (i.val+1)))⟩,
    fun i _ hs => (family i).free_card ((F i).detect (hF i)) hs,
    fun i j => deck_of_match ((F i).indep (fun _ => Nat.succ_pos _))
      ((F j).indep (fun _ => Nat.succ_pos _)) ((F i).detect (hF i)) ((F j).detect (hF j))
      (chain (reverse (based i)) (based j))⟩

theorem realizes : Realizes 8 (fun i : Fin 4 => ZMod (i.val + 1)) :=
  realize (fun _ _ => Nat.succ_pos _) layout _ (fun i =>
    ⟨AddEquiv.piUnique (fun _ : Unit => ZMod (i.val+1))⟩)

theorem four_orders : Many 8 4 := by
  refine ⟨fun i => ZMod (i.val+1),inferInstance,realizes,?_⟩
  rintro i j ⟨e⟩
  have he : Fintype.card (ZMod (i.val+1)) = Fintype.card (ZMod (j.val+1)) :=
    Fintype.card_congr e.toEquiv
  rw [ZMod.card,ZMod.card] at he
  exact Fin.ext (Nat.succ.inj he)
end
end EightDeck
#print axioms EightDeck.chain
#print axioms EightDeck.based
#print axioms EightDeck.layout
#print axioms EightDeck.explicit_family
#print axioms EightDeck.realizes
#print axioms EightDeck.four_orders

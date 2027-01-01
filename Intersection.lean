module
public import CommonFaces
@[expose] public section

/-! The exact intersection and number of top faces, including every
partial choice of options. No distinctness of the target groups is needed. -/
open HomotopyTypes Layers
open scoped Classical
namespace SingleSlot
noncomputable section
variable {I : Type} {n k d : ℕ} {Y : Faces n} {e : Options n k I}

theorem tops_card (Z : Faces n) : (tops d Z).card = (topFaces d Z).ncard := by
  have he : (tops d Z : Set (Finset (Fin n))) = topFaces d Z := by
    ext; exact mem_tops
  rw [← he,Set.ncard_coe_finset]

namespace FamilyFrame
variable (h : FamilyFrame d Y e)
include h

theorem intersection [Nontrivial I] : (⋂ i, diagonalTree Y e i) = Y := by
  ext F
  constructor
  · intro hf
    by_contra hn
    obtain ⟨i,j,hij⟩ := exists_pair_ne I
    have one (a : I) : ∃ p, e (p,a) = F := by
      obtain ⟨_,⟨p,rfl⟩,he⟩ := (Set.mem_iInter.mp hf a : F ∈ Y ∪ e '' picks (fun _ => a)).resolve_left hn
      exact ⟨p,he⟩
    obtain ⟨p,hp⟩ := one i
    obtain ⟨q,hq⟩ := one j
    exact hij (congrArg Prod.snd (h.inject (hp.trans hq.symm)))
  · exact fun hy => Set.mem_iInter.mpr (fun _ => Or.inl hy)

theorem count (S : Set (Fin k × I)) :
    (tops d (Y ∪ e '' S)).card = (tops d Y).card + S.ncard := by
  have eq : topFaces d (Y ∪ e '' S) = topFaces d Y ∪ e '' S := by
    ext F
    constructor
    · rintro ⟨hy|ha,hc⟩
      · exact Or.inl ⟨hy,hc⟩
      exact Or.inr ha
    · rintro (⟨hy,hc⟩|⟨p,hp,rfl⟩)
      · exact ⟨Or.inl hy,hc⟩
      exact ⟨Or.inr ⟨p,hp,rfl⟩,(h.outside _).2⟩
  have hd : Disjoint (topFaces d Y) (e '' S) := by
    rw [Set.disjoint_left]
    rintro _ ⟨hy,_⟩ ⟨p,_,rfl⟩
    exact (h.outside p).1 hy
  rw [tops_card,tops_card,eq,Set.ncard_union_eq hd,Set.ncard_image_of_injective _ h.inject]

theorem deficit (s : Fin k → I) :
    (tops d Y).card + k = (tops d (filled Y e s)).card := by
  rw [filled,h.count,card_picks]

theorem rank [Nonempty I] : (tops d Y).card + k = (n-1).choose d := by
  let s := fun _ : Fin k => Classical.arbitrary I
  rw [h.deficit s,tops_card,(h.trees s).2.2.2.2.2.1,Fintype.card_fin]

theorem all_counts [Nonempty I] (S : Set (Fin k × I)) :
    (tops d (Y ∪ e '' S)).card + k = (n-1).choose d + S.ncard := by
  rw [h.count,← h.rank]; omega

theorem simplicial [Nonempty I] : IsComplex Y := by
  let s := fun _ : Fin k => Classical.arbitrary I
  intro F hf F' hs
  have hc := (h.trees s).2.2.2.1 F (Or.inl hf)
  by_cases he : F' = F
  · exact he.symm ▸ hf
  have := Finset.card_lt_card (show F' ⊂ F from ⟨hs,fun hh => he (Finset.Subset.antisymm hs hh)⟩)
  exact h.skel _ (by omega)

end FamilyFrame

theorem required {T : Type} [AddCommGroup T] [Finite T] {G : I → Type}
    [∀ i, AddCommGroup (G i)] (h : Joint d T G Y e) : compatible T G k := by
  intro i p t
  have : Fact p.val.Prime := ⟨p.property⟩
  exact necessity (X:=diagonalTree Y e i) (fun _ h' => Or.inl h')
    (fun F hh => h.skel F hh.le) (h.deficit (fun _ => i))
    (G i) T h.commonH.some (h.targets i).2.2.2.2.2.2.2.1.some p.val t
end
end SingleSlot
#print axioms SingleSlot.FamilyFrame.intersection
#print axioms SingleSlot.FamilyFrame.rank
#print axioms SingleSlot.FamilyFrame.all_counts
#print axioms SingleSlot.required

module
public import Cube
public import RealizationV3
@[expose] public section


/-! Convert the simultaneous swaps of the homotopy-types construction
into an actual isometric cube of rational trees. -/
open Finset HomotopyTypes
open scoped Classical
namespace Layers
noncomputable section
variable {I V : Type} [Fintype I] [LinearOrder V] [Fintype V] {d : ℕ} {m : I → ℕ}

abbrev groupAt (m : I → ℕ) (u : I → Bool) := ∀ i : {i // u i ≠ true}, ZMod (m i.val)

theorem tree_cube (hx : Exchanges V d m) :
    ∃ (Z : (I → Bool) → Set (Finset V)) (B : Finset (Finset V)) (e : I → Bool → Finset V),
      Cube Z B e d ∧ (∀ u, RealizesTree d (Z u) (groupAt m u)) ∧
      RealizesTree d (Z (fun _ => false)) (∀ i, ZMod (m i)) := by
  obtain ⟨T,f,g,ht,hf,hg,hfg,hall⟩ := hx
  let Z := fun u : I → Bool => (T \ f '' {i | u i = true}) ∪ g '' {i | u i = true}
  let B := tops d T \ univ.image f
  let e := fun i b => cond b (g i) (f i)
  have hd (i j : I) : f i ≠ g j := fun he => (hfg j).2.1 (he ▸ (hfg i).1.1)
  have hr : ∀ u, RealizesTree d (Z u) (groupAt m u) := fun u => hall {i | u i = true}
  refine ⟨Z,B,e,⟨fun u F h => (hr u).2.2.1 F h.le,?_,?_,?_⟩,hr,?_⟩
  · intro i b j c hh
    cases b <;> cases c
    · exact ⟨hf hh,rfl⟩
    · exact (hd _ _ hh).elim
    · exact (hd _ _ hh.symm).elim
    · exact ⟨hg hh,rfl⟩
  · intro i b hi
    cases b
    · exact (mem_sdiff.mp hi).2 (mem_image_of_mem f (mem_univ i))
    · exact (hfg i).2.1 (mem_tops.mp (mem_sdiff.mp hi).1).1
  · intro u
    ext F
    rw [mem_tops,mem_union]
    constructor
    · rintro ⟨(⟨hm,hn⟩|⟨i,hi,rfl⟩),hc⟩
      · by_cases h : F ∈ univ.image f
        · obtain ⟨i,_,rfl⟩ := mem_image.mp h
          have he : u i ≠ true := fun hi => hn ⟨i,hi,rfl⟩
          exact Or.inr (mem_image.mpr ⟨i,mem_univ _,by simp [e,he]⟩)
        · exact Or.inl (mem_sdiff.mpr ⟨mem_tops.mpr ⟨hm,hc⟩,h⟩)
      · change u i = true at hi
        exact Or.inr (mem_image.mpr ⟨i,mem_univ _,by simp [e,hi]⟩)
    · rintro (hb|ha)
      · obtain ⟨ht,hn⟩ := mem_sdiff.mp hb
        obtain ⟨ht,hc⟩ := mem_tops.mp ht
        refine ⟨Or.inl ⟨ht,?_⟩,hc⟩
        rintro ⟨i,_,rfl⟩
        exact hn (mem_image_of_mem f (mem_univ i))
      · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
        cases he : u i
        · refine ⟨Or.inl ⟨(hfg i).1.1,?_⟩,(hfg i).1.2⟩
          rintro ⟨j,hj,hji⟩
          have hj' : j = i := hf hji
          subst j; exact Bool.false_ne_true (he.symm.trans hj)
        · exact ⟨Or.inr ⟨i,he,rfl⟩,(hfg i).2.2⟩
  · simpa [Z] using ht
end
end Layers
#print axioms Layers.tree_cube

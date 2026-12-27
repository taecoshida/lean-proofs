import CostFloor
open HomotopyTypes HomotopyTypes.Blocks Layers VertexCost Real Filter Topology
namespace SingleSlot.Quantitative
noncomputable section


open Finset
open scoped Classical
variable {I K : Type} [Fintype K]

def varying (u : I → K → Bool) := univ.filter fun k => ∃ i j, u i k ≠ u j k

theorem varies_at (u : I → K → Bool) (i : I) (k : K) :
    k ∈ varying u ↔ ∃ j, u i k ≠ u j k := by
  simp only [varying,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨a,b,hab⟩
    by_cases he : u i k = u a k
    · exact ⟨b,he.symm ▸ hab⟩
    exact ⟨a,he⟩
  rintro ⟨j,h⟩
  exact ⟨i,j,h⟩

theorem lost {n d : ℕ} {Z : (K → Bool) → Faces n} {B : Finset (Finset (Fin n))}
    {e : K → Bool → Finset (Fin n)} (h : Cube Z B e d) (u : I → K → Bool) (i : I) :
    (tops d (⋂ j, Z (u j))).card + (varying u).card = (tops d (Z (u i))).card := by
  have hs : tops d (⋂ j, Z (u j)) ⊆ tops d (Z (u i)) := by
    intro F hf
    obtain ⟨ha,hb⟩ := mem_tops.mp hf
    exact mem_tops.mpr ⟨Set.mem_iInter.mp ha i,hb⟩
  have hh (F : Finset (Fin n)) : F ∈ tops d (⋂ j, Z (u j)) ↔ ∀ j, F ∈ tops d (Z (u j)) := by
    simp only [mem_tops,Set.mem_iInter]
    exact ⟨fun ⟨a,b⟩ j => ⟨a j,b⟩,fun a => ⟨fun j => (a j).1,(a i).2⟩⟩
  have he : tops d (Z (u i)) \ tops d (⋂ j, Z (u j)) =
      (varying u).image (fun k => e k (u i k)) := by
    ext F
    simp only [Finset.mem_sdiff,hh]
    simp only [h.top,Finset.mem_union]
    constructor
    · rintro ⟨hb|ha,hn⟩
      · exact False.elim (hn fun _ => Or.inl hb)
      obtain ⟨k,_,rfl⟩ := mem_image.mp ha
      refine mem_image.mpr ⟨k,(varies_at u i k).mpr ?_,rfl⟩
      by_contra! hu
      exact hn (fun j => Or.inr (mem_image.mpr ⟨k,mem_univ _,congrArg (e k) (hu j).symm⟩))
    intro hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    obtain ⟨j,hj⟩ := (varies_at u i k).mp hk
    refine ⟨Or.inr (mem_image_of_mem _ (mem_univ k)),fun hn => ?_⟩
    obtain ⟨l,_,hl⟩ := mem_image.mp ((hn j).resolve_left (h.outside _ _))
    obtain ⟨rfl,h'⟩ := h.inject _ _ _ _ hl
    exact hj h'.symm
  have hc := congrArg Finset.card he
  rw [card_sdiff_of_subset hs,card_image_of_injective _ (fun _ _ hx => (h.inject _ _ _ _ hx).1)]
    at hc
  have := card_le_card hs
  omega

#print axioms lost
end
end SingleSlot.Quantitative

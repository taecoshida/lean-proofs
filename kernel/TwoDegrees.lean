import FaceRanks
open HomotopyTypes Layers Finset Module Triangular
open scoped Classical
namespace SingleSlot
namespace Degrees
noncomputable section
variable {I X : Type} {d n k l : ℕ} {Y Z : Faces n} {e : Options n k I}

theorem euler (h : full d Z) :
    finrank ℤ (cycles Z (d+1)) + finrank ℤ (cycles Z d) =
    (tops d Z).card + finrank ℤ (Homology Z d) := by
  let C := chains Z (d+1)
  let B := cycles Z d
  let f := boundary.domRestrict C
  let N := (C.map boundary).comap B.subtype
  have he : N.map B.subtype = f.range := by
    ext x
    constructor
    · rintro ⟨y,⟨z,hz,hzy⟩,rfl⟩
      exact ⟨⟨z,hz⟩,hzy⟩
    rintro ⟨z,rfl⟩
    exact ⟨⟨_,boundary_cycle h z.property⟩,⟨_,z.property,rfl⟩,rfl⟩
  have hi : f.ker.map C.subtype = cycles Z (d+1) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,hz⟩
    rintro ⟨hz,hb⟩
    exact ⟨⟨x,hz⟩,hb,rfl⟩
  have hx := f.finrank_range_add_finrank_ker
  rw [← he,Submodule.finrank_map_subtype_eq,← Submodule.finrank_map_subtype_eq C,hi] at hx
  have hy := N.finrank_quotient_add_finrank
  change finrank ℤ (Homology Z d) + finrank ℤ N = finrank ℤ (cycles Z d) at hy
  change _ + _ = finrank ℤ (chains Z (d+1)) at hx
  rw [top_rank] at hx
  omega

theorem same_chains (h : ∀ F : Finset (Fin n), F.card = k → (F ∈ Y ↔ F ∈ Z)) :
    chains Y k = chains Z k := by
  ext z
  exact ⟨fun hz F hf => ⟨(h F (hz F hf).2).mp (hz F hf).1,(hz F hf).2⟩,
    fun hz F hf => ⟨(h F (hz F hf).2).mpr (hz F hf).1,(hz F hf).2⟩⟩

theorem full_rank (h : full d Z) {A : Type} [AddCommGroup A] [Finite A]
    (hy : RealizesTree d Y A) :
    finrank ℤ (cycles Z d) = (n-1).choose d := by
  obtain ⟨_,_,hs,hb,_,hc,_,⟨e⟩,ho⟩ := hy
  have eq : chains Z d = chains Y d := same_chains fun F he =>
    iff_of_true (h F he) (hs F he.le)
  have ha := e.toIntLinearEquiv.finrank_eq.trans (finite_rank A)
  have : Subsingleton (Homology Y (d+1)) := ho _ (by omega)
  have ht := (topIso hb).symm.finrank_eq.trans finrank_zero_of_subsingleton
  have he := euler (Z:=Y) (d:=d) (fun F hF => hs F hF.le)
  rw [ht,zero_add,ha,add_zero,tops_card,hc,Fintype.card_fin] at he
  rw [cycles,eq]; exact he

end
end Degrees
end SingleSlot
#print axioms SingleSlot.Degrees.full_rank

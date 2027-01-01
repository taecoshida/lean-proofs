module
public import Eventual
public import DirectSummand
@[expose] public section

/-! The Boolean cube and shortest paths. The endpoint argument also
applies to paths outside the cube with the same length. -/
open Finset HomotopyTypes Layers
open scoped Classical
namespace SingleSlot
noncomputable section
variable {n d k : ℕ} {A H : Type} [AddCommGroup A] [AddCommGroup H]
  {Y : Faces n} {e : Options n k Bool}

theorem cube (h : FamilyFrame d Y e) :
    Cube (filled Y e) (tops d Y) (fun j b => e (j,b)) d := by
  refine ⟨fun _ F hf => Or.inl (h.skel F hf.le),?_,?_,?_⟩
  · intro i a j b he
    exact Prod.mk.inj (h.inject he)
  · intro i b hi
    exact (h.outside (i,b)).1 (mem_tops.mp hi).1
  · intro s
    ext F
    rw [mem_tops,mem_union,mem_tops]
    constructor
    · rintro ⟨hy|⟨_,⟨j,rfl⟩,rfl⟩,hc⟩
      · exact Or.inl ⟨hy,hc⟩
      exact Or.inr (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
    · rintro (⟨hy,hc⟩|ha)
      · exact ⟨Or.inl hy,hc⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      exact ⟨Or.inr ⟨_,⟨j,rfl⟩,rfl⟩,(h.outside _).2⟩

variable [Finite A] [Finite H]

theorem subpaths {Z : ℕ → Faces n} (hw : walk d (dist A H) Z)
    (h₀ : RealizesTree d (Z 0) A) (h₁ : RealizesTree d (Z (dist A H)) H) :
    ∀ i j, i ≤ j → j ≤ dist A H → dist (Homology (Z i) d) (Homology (Z j) d) = j-i := by
  let f := h₀.2.2.2.2.2.2.2.1.some
  let g := h₁.2.2.2.2.2.2.2.1.some
  have : Finite (Homology (Z 0) d) := Finite.of_injective f f.injective
  have : Finite (Homology (Z (dist A H)) d) := Finite.of_injective g g.injective
  exact sharp_subpaths hw (dist_equiv f g)

theorem path {e : Options n (dist A H) Bool}
    (h : FamilyFrame d Y e) (h₀ : RealizesTree d (diagonalTree Y e false) A)
    (h₁ : RealizesTree d (diagonalTree Y e true) H) : solved (Fin n) d A H := by
  let u := fun _ : Fin (dist A H) => false
  let v := fun _ : Fin (dist A H) => true
  have hc := cube h
  obtain ⟨w,h0,h1,hw⟩ := (cube_distance hc u v).1
  have he : (different u v).card = dist A H := by simp [different,u,v]
  rw [he] at h1 hw
  let Z := filled Y e ∘ w
  have ht : RealizesTree d (Z 0) A := by
    change RealizesTree d (filled Y e (w 0)) _
    rw [h0]; exact h₀
  have hl : RealizesTree d (Z (dist A H)) H := by
    change RealizesTree d (filled Y e (w (dist A H))) _
    rw [h1]; exact h₁
  refine ⟨Z,hw,ht,hl,fun i => h.trees _,?_,?_,subpaths hw ht hl⟩
  · simp only [Z,Function.comp_apply,h0,h1,cube_extra hc]
    simp [different,u,v]
  · simp only [Z,Function.comp_apply,h0,h1,cube_extra hc,he]

end
end SingleSlot
#print axioms SingleSlot.cube
#print axioms SingleSlot.subpaths
#print axioms SingleSlot.path

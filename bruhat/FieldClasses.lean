import Homothetic
import IndexFormula
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


variable {A B : Mat}

theorem scale_iff (hb : B.det ≠ 0) : Same A B ↔
    ∃ c : F, c ≠ 0 ∧ dilation c (model A) = model B := by
  rw [homothety hb]
  constructor
  · rintro ⟨s,t,hs,ht,he⟩
    have hi := congrArg (Set.image embed) he
    rw [← model_lattice,← model_lattice,model_scale,model_scale] at hi
    refine ⟨(inc t)⁻¹ * inc s,mul_ne_zero (inv_ne_zero (inc_ne ht)) (inc_ne hs),?_⟩
    rw [← compose_scale,hi,compose_scale,inv_mul_cancel₀ (inc_ne ht),trivial_scale]
  rintro ⟨c,hc,he⟩
  obtain ⟨s,t,ht,hst⟩ := IsFractionRing.div_surjective R c
  have ht' := nonZeroDivisors.ne_zero ht
  change inc s / inc t = c at hst
  have hs : inc s = c * inc t := (div_eq_iff (inc_ne ht')).mp hst
  have hn : s ≠ 0 := by intro h; rw [h,map_zero] at hs; exact mul_ne_zero hc (inc_ne ht') hs.symm
  refine ⟨s,t,hn,ht',?_⟩
  apply (Set.image_injective.mpr embed_inj)
  rw [← model_lattice,← model_lattice,model_scale,model_scale,hs,mul_comm c,← compose_scale,he]

theorem field_class {ha : A.det ≠ 0} {hb : B.det ≠ 0} :
    vertex A ha = vertex B hb ↔ ∃ c : F, c ≠ 0 ∧ dilation c (model A) = model B :=
  vertex_eq.trans (scale_iff hb)

theorem index_transfer {A B : Mat} (h : indexThree A B) :
    ∃ f : model A → ZMod 3, Function.Surjective f ∧
      ∀ x y, f x = f y ↔ x.val - y.val ∈ model B := by
  obtain ⟨f,hf,he⟩ := h
  let g : lattice A → model A := fun x => ⟨embed x.val,by
    change embed _ ∈ (model A : Set Plane)
    rw [model_lattice]
    exact ⟨_,x.property,rfl⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ h => Subtype.ext (embed_inj (congrArg Subtype.val h)),?_⟩
    rintro ⟨v,hv⟩
    change v ∈ (model A : Set Plane) at hv
    rw [model_lattice] at hv
    obtain ⟨u,hu,rfl⟩ := hv
    exact ⟨⟨u,hu⟩,rfl⟩
  let e := Equiv.ofBijective g hg
  refine ⟨f ∘ e.symm,hf.comp e.symm.surjective,fun x y => ?_⟩
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  simp only [Function.comp_apply,e.symm_apply_apply,he]
  change _ ↔ embed u.val - embed v.val ∈ (model B : Set Plane)
  have hx : embed u.val - embed v.val = embed (u.val - v.val) := by
    funext j; simp [embed]
  rw [hx,model_lattice]
  exact ⟨fun hh => ⟨_,hh,rfl⟩,fun ⟨_,hw,he'⟩ => embed_inj he' ▸ hw⟩

theorem field_action (A B : Mat) :
    (model (A*B) : Set Plane) = (inc.mapMatrix A).mulVec '' (model B : Set Plane) := by
  rw [model_lattice,model_lattice,Set.image_image]
  have he (v : Vec) : inc.mapMatrix A *ᵥ embed v = embed (A *ᵥ v) :=
    funext fun j => (inc.map_mulVec _ _ _).symm
  ext x
  constructor
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨_,⟨v,rfl⟩,by simp only [he,mulVec_mulVec]⟩
  rintro ⟨_,⟨v,rfl⟩,rfl⟩
  exact ⟨_,⟨v,rfl⟩,by simp only [he,mulVec_mulVec]⟩

#print axioms field_class
#print axioms index_transfer
#print axioms field_action
end
end KSProbe.BT

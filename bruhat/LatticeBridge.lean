import FieldClasses
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


variable {x y : Vertex} {L N : Submodule R Plane} {A B : Mat}

def represents (x : Vertex) (L : Submodule R Plane) :=
  full L ∧ ∃ (A : Mat) (ha : A.det ≠ 0) (s : R), x = vertex A ha ∧ s ≠ 0 ∧
    (model A : Set Plane) = dilation (inc s) L

theorem standard {ha : A.det ≠ 0} : represents (vertex A ha) (model A) :=
  ⟨model_full A ha,A,ha,1,rfl,one_ne_zero,by rw [map_one,trivial_scale]⟩

theorem all_classes (h : full L) : ∃ x, represents x L := by
  obtain ⟨B,hb,rfl⟩ := frame_of_full L h
  obtain ⟨s,A,hs,ha,he⟩ := integral_rep B hb
  exact ⟨vertex A ha,h,A,ha,s,rfl,hs,by rw [model,he,scalar_span]⟩

theorem same_class (h : represents x L) (h' : represents y N) :
    x = y ↔ ∃ c : F, c ≠ 0 ∧ dilation c L = N := by
  obtain ⟨_,A,ha,s,rfl,hs,he⟩ := h
  obtain ⟨_,B,hb,t,rfl,ht,hf⟩ := h'
  rw [field_class,he,hf]
  constructor
  · rintro ⟨c,hc,hg⟩
    refine ⟨(inc t)⁻¹ * (c*inc s),mul_ne_zero (inv_ne_zero (inc_ne ht))
      (mul_ne_zero hc (inc_ne hs)),?_⟩
    rw [← compose_scale,← compose_scale,hg,compose_scale,inv_mul_cancel₀ (inc_ne ht),trivial_scale]
  rintro ⟨c,hc,hg⟩
  refine ⟨inc t*c / inc s,div_ne_zero (mul_ne_zero (inc_ne ht) hc) (inc_ne hs),?_⟩
  rw [compose_scale,div_mul_cancel₀ _ (inc_ne hs),← compose_scale,hg]

theorem common (h : represents x L) (h' : represents y N) :
    ∃ (A B : Mat) (ha : A.det ≠ 0) (hb : B.det ≠ 0) (s : F),
      x = vertex A ha ∧ y = vertex B hb ∧ (model A : Set Plane) = dilation s L ∧
      (model B : Set Plane) = dilation s N := by
  obtain ⟨_,A,ha,s,rfl,hs,he⟩ := h
  obtain ⟨_,B,hb,t,rfl,ht,hf⟩ := h'
  refine ⟨t • A,s • B,by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ ht) ha,
    by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ hs) hb,inc t * inc s,
    vertex_eq.mpr (Same.scalar ht A).symm,vertex_eq.mpr (Same.scalar hs B).symm,?_,?_⟩
  · rw [model_scale,he,compose_scale]
  rw [model_scale,hf,compose_scale,mul_comm]

theorem inclusion : (model A : Set Plane) ⊆ model B ↔ lattice A ⊆ lattice B := by
  rw [model_lattice,model_lattice]
  exact Set.image_subset_image_iff embed_inj

theorem edges (x y : Vertex) : tree.Adj x y ↔
    x ≠ y ∧ ∃ L N : Submodule R Plane, represents x L ∧ represents y N ∧
    dilation 3 L ⊆ N ∧ N ≤ L ∧
      ∃ f : L → ZMod 3, Function.Surjective f ∧ ∀ u v, f u = f v ↔ u.val-v.val ∈ N := by
  constructor
  · intro hh
    obtain ⟨hne,A,B,ha,hb,hx,hy,hl,hr,hi⟩ := (index_formula _ _).mp hh
    subst x y
    have h₁ := inclusion.mpr hl
    rw [model_scale,map_ofNat] at h₁
    exact ⟨hne,model A,model B,standard,standard,h₁,inclusion.mpr hr,index_transfer hi⟩
  rintro ⟨hne,L,N,hL,hN,hl,hr,_⟩
  obtain ⟨A,B,ha,hb,s,hx,hy,he,hf⟩ := common hL hN
  refine ⟨hne,A,B,ha,hb,hx,hy,inclusion.mp ?_,inclusion.mp ?_⟩
  · rw [model_scale,he,hf,map_ofNat,compose_scale,mul_comm,← compose_scale]
    exact Set.image_mono hl
  rw [he,hf]
  exact Set.image_mono hr

#print axioms all_classes
#print axioms same_class
#print axioms edges
end
end KSProbe.BT

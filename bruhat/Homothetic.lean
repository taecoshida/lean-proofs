import FieldLattices
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


def embed (v : Vec) : Plane := inc ∘ v
def model (A : Mat) := span (inc.mapMatrix A)
def dilation (c : F) (S : Set Plane) := (fun x => c • x) '' S

theorem embed_inj : Function.Injective embed := fun _ _ h =>
  funext (fun i => inc_inj (congrFun h i))

theorem scalar_span (A : FM) (c : F) :
    (span (c • A) : Set Plane) = dilation c (span A) := by
  have he (v : Vec) : ∑ i, v i • (c • A).col i = c • ∑ i, v i • A.col i := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm (v i) c (A.col i)
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
    exact ⟨_,(Submodule.mem_span_range_iff_exists_fun R).mpr ⟨v,rfl⟩,(he v).symm.trans hv⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨v,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hy
  exact (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨v,he v⟩

theorem model_full (A : Mat) (ha : A.det ≠ 0) : full (model A) := by
  apply full_frame
  rw [← RingHom.map_det]
  exact inc_ne ha

theorem model_lattice (A : Mat) : (model A : Set Plane) = embed '' lattice A := by
  have he (v : Vec) : ∑ i, v i • (inc.mapMatrix A).col i = embed (A *ᵥ v) := by
    funext j
    simp only [Finset.sum_apply,Algebra.smul_def,embed,Function.comp_apply,
      mulVec,dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
    exact ⟨_,⟨v,rfl⟩,(he v).symm.trans hv⟩
  rintro ⟨_,⟨v,rfl⟩,rfl⟩
  exact (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨v,he v⟩

theorem model_scale (A : Mat) (s : R) :
    (model (s • A) : Set Plane) = dilation (inc s) (model A) := by
  have he : inc.mapMatrix (s • A) = inc s • inc.mapMatrix A := Matrix.ext fun i j =>
    map_mul inc s (A i j)
  rw [model,he,scalar_span]
  rfl

theorem compose_scale (a b : F) (L : Set Plane) :
    dilation a (dilation b L) = dilation (a*b) L := by
  simp only [dilation,Set.image_image,smul_smul]

theorem trivial_scale (L : Set Plane) : dilation 1 L = L := by simp [dilation]

theorem full_model (L : Submodule R Plane) (h : full L) :
    ∃ (A : Mat) (s : F), A.det ≠ 0 ∧ s ≠ 0 ∧ (model A : Set Plane) = dilation s L := by
  obtain ⟨B,hb,rfl⟩ := frame_of_full L h
  obtain ⟨a,A,ha,ha',he⟩ := integral_rep B hb
  exact ⟨A,inc a,ha',inc_ne ha,by rw [model,he,scalar_span]⟩

#print axioms full_model
#print axioms model_lattice
end
end KSProbe.BT

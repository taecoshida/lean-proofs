import LatticeGraph
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


def residues (i : Fin 4) (x : Vec) : Fin 2 → ZMod 3 := red ∘ (D i *ᵥ x)

theorem reduce_vec (i : Fin 4) (x : Vec) :
    residues i x = L i *ᵥ (red ∘ x) := by
  rw [← D_red]
  exact funext (red.map_mulVec _ _)

theorem in_D (i : Fin 4) (x : Vec) : x ∈ lattice (D i) ↔ residues i x = 0 := by
  constructor
  · rintro ⟨v,rfl⟩
    funext j
    change red ((D i *ᵥ D i *ᵥ v) j) = 0
    rw [mulVec_mulVec,D_sq,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul,map_mul,map_neg,red_three,neg_zero,zero_mul]
  intro h
  have hv : ∀ j, ∃ v : R, (D i *ᵥ x) j = 3*v :=
    fun j => (red_zero _).mp (congrFun h j)
  choose v he using hv
  have he' : D i *ᵥ x = (3:R) • v := funext he
  refine ⟨-v,?_⟩
  apply Matrix.mulVec_injective_of_det_ne_zero (full_D i)
  rw [mulVec_mulVec,D_sq,smul_mulVec,one_mulVec,neg_smul,smul_neg,neg_neg,he']

theorem line (i : Fin 4) :
    ∃ j, Function.Surjective (fun x => residues i x j) ∧
      ∀ x y, residues i x j = residues i y j ↔ x-y ∈ lattice (D i) := by
  have ht : ∀ i, ∃ j : Fin 2,
      (∀ t : ZMod 3, ∃ v : Fin 2 → ZMod 3, (L i *ᵥ v) j = t) ∧
      ∀ v : Fin 2 → ZMod 3, (L i *ᵥ v) j = 0 → L i *ᵥ v = 0 := by decide +kernel
  obtain ⟨j,hs,hk⟩ := ht i
  refine ⟨j,?_,fun x y => ?_⟩
  · intro t
    obtain ⟨v,hv⟩ := hs t
    let x : Vec := fun i => (v i).val
    have he : red ∘ x = v := by funext u; simp [x]
    exact ⟨x,by change residues i x j = t; rw [reduce_vec,he,hv]⟩
  have he : residues i (x-y) = residues i x - residues i y := by
    funext u
    simp only [residues,mulVec_sub,Function.comp_apply,Pi.sub_apply,map_sub]
  rw [in_D,he,sub_eq_zero,reduce_vec,reduce_vec]
  constructor
  · intro h
    apply sub_eq_zero.mp
    rw [← mulVec_sub]
    exact hk _ (by rw [mulVec_sub,Pi.sub_apply,h,sub_self])
  exact fun h => congrFun h _

/-- A numbering of the additive cosets of B in A by all three residues. -/
def indexThree (A B : Mat) :=
  ∃ f : lattice A → ZMod 3, Function.Surjective f ∧
    ∀ x y, f x = f y ↔ x.val - y.val ∈ lattice B

theorem step_index (A : Mat) (ha : A.det ≠ 0) (i : Fin 4) : indexThree A (A * D i) := by
  let f : Vec ≃ lattice A := Equiv.ofInjective A.mulVec (Matrix.mulVec_injective_of_det_ne_zero ha)
  obtain ⟨j,hj,hk⟩ := line i
  refine ⟨(fun x => residues i x j) ∘ f.symm,hj.comp f.symm.surjective,fun x y => ?_⟩
  obtain ⟨u,rfl⟩ := f.surjective x
  obtain ⟨v,rfl⟩ := f.surjective y
  simp only [Function.comp_apply,f.symm_apply_apply,hk]
  change _ ↔ A *ᵥ u - A *ᵥ v ∈ _
  rw [← mulVec_sub]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,by rw [← mulVec_mulVec,hw]⟩
  rintro ⟨w,hw⟩
  exact ⟨w,Matrix.mulVec_injective_of_det_ne_zero ha ((mulVec_mulVec _ _ _).trans hw)⟩

#print axioms step_index
end
end KSProbe.BT

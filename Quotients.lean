module

public import Integral
public import Nerve

@[expose] public section

/-! Comparison with Mathlib's integer-coefficient singular homology.
The shift by one accounts for the empty simplex in the augmented complex. -/
namespace VChain.Sing
noncomputable section
open CategoryTheory VertexCounting
variable {X : Type} [TopologicalSpace X] {k : ℕ}

abbrev src (X : Type) [TopologicalSpace X] (k : ℕ) := (mc X).sc' (k+2) (k+1) k
abbrev sy (X : Type) [TopologicalSpace X] (k : ℕ) := (sing X).Z Set.univ (k+2)
attribute [local instance 2000] Submodule.module

def readCycles (X : Type) [TopologicalSpace X] (k : ℕ) :
    (rawD X k).ker →ₗ[ℤ] sy X k :=
  ((unpack X (k+1)).comp (rawD X k).ker.subtype).codRestrict (sy X k) fun z => by
    refine ⟨unpack_mem z.val,LinearMap.mem_ker.mpr ?_⟩
    change bd X (unpack X (k+1) z.val) = 0
    rw [unpack_d,LinearMap.mem_ker.mp z.property,map_zero]

def cycleIso (X : Type) [TopologicalSpace X] (k : ℕ) : (rawD X k).ker ≃ₗ[ℤ] sy X k :=
  LinearEquiv.ofBijective (readCycles X k) (by
    constructor
    · intro x y h
      exact Subtype.ext (unpack_inj X (k+1) (congrArg (fun z : sy X k => z.val) h))
    · intro z
      obtain ⟨y,hy⟩ := unpack_surj (X := X) (k := k+1) z.property.1
      have hz : bd X z.val = 0 := LinearMap.mem_ker.mp z.property.2
      have h : rawD X k y = 0 := by
        apply unpack_inj X k
        rw [← unpack_d,hy,hz,map_zero]
      exact ⟨⟨y,LinearMap.mem_ker.mpr h⟩,Subtype.ext hy⟩)

theorem iso_val (x : (rawD X k).ker) :
    (cycleIso X k x).val = unpack X (k+1) x.val := rfl

theorem readBoundaries (X : Type) [TopologicalSpace X] (k : ℕ) :
    (src X k).moduleCatToCycles.range.map (cycleIso X k).toLinearMap =
      (sing X).D Set.univ (k+2) := by
  ext z
  constructor
  · rintro ⟨x,⟨w,rfl⟩,rfl⟩
    exact ⟨unpack X (k+2) w,unpack_mem w,unpack_d w⟩
  · intro h
    obtain ⟨t,ht,he⟩ := (show ∃ t ∈ allCh X (k+3), bd X t = z.val from h)
    obtain ⟨w,hw⟩ := unpack_surj ht
    refine ⟨(src X k).moduleCatToCycles w,⟨w,rfl⟩,Subtype.ext ?_⟩
    change unpack X (k+1) (rawD X (k+1) w) = z.val
    rw [← unpack_d,hw,he]

def integral_equiv (X : Type) [TopologicalSpace X] (k : ℕ) :
    ((integralHomology (k+1)).obj (TopCat.of X)) ≃ₗ[ℤ] SGroup X (k+2) := by
  let e := (mc X).homologyIsoSc' (k+2) (k+1) k
    ((ComplexShape.down ℕ).prev_eq' (by rfl)) ((ComplexShape.down ℕ).next_eq' (by rfl))
  let f := e ≪≫ (src X k).moduleCatHomologyIso
  exact (f.toLinearEquiv).trans (Submodule.Quotient.equiv _ _ (cycleIso X k)
    (readBoundaries X k))

theorem positive_fill [ContractibleSpace X] {z : Group X} (hz : z ∈ allCh X (k+2))
    (hc : bd X z = 0) : ∃ w ∈ allCh X (k+3), bd X w = z := by
  have hh := (acyclic_of_contractible X).2 (k+1) (Nat.succ_ne_zero _)
  let e := integral_equiv X k
  let t : sy X k := ⟨z,hz,LinearMap.mem_ker.mpr hc⟩
  have eq : (Submodule.Quotient.mk t : SGroup X (k+2)) = 0 :=
    e.symm.injective (hh.elim _ _)
  exact (Submodule.Quotient.mk_eq_zero _).mp eq

end
end VChain.Sing
#print axioms VChain.Sing.integral_equiv
#print axioms VChain.Sing.positive_fill

module

public import SingularFrame
public import TopologyBridge
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

/-! Identify the explicit free chain complex with Mathlib's categorical
construction in positive homological degrees. -/
namespace VChain.Sing
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial
variable {X : Type} [TopologicalSpace X] {k : ℕ}

abbrev coeff := ModuleCat.of ℤ ℤ
abbrev ss (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
abbrev mc (X : Type) [TopologicalSpace X] := (ss X).chainComplex coeff
abbrev raw (X : Type) [TopologicalSpace X] (k : ℕ) := (mc X).X k
abbrev idx (X : Type) [TopologicalSpace X] (k : ℕ) := (ss X) _⦋k⦌
abbrev allCh (X : Type) [TopologicalSpace X] (k : ℕ) := (sing X).ch Set.univ k
abbrev SGroup (X : Type) [TopologicalSpace X] (k : ℕ) := (sing X).Hom Set.univ k

def chart (X : Type) [TopologicalSpace X] (k : ℕ) : idx X k ≃ C(Dm (k+1),X) :=
  TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋k⦌)

theorem chart_face (p : idx X (k+1)) (i : Fin (k+2)) :
    chart X k ((ss X).δ i p) = (chart X (k+1) p).comp (faceMap i) := by
  ext x : 1
  rfl

abbrev inj (p : idx X k) : coeff ⟶ raw X k := (ss X).ιChainComplex (R := coeff) p

def term (p : idx X k) : allCh X (k+1) :=
  ⟨atom (chart X k p),atom_mem (Set.mem_univ _)⟩

def readChain (X : Type) [TopologicalSpace X] (k : ℕ) :
    raw X k ⟶ ModuleCat.of ℤ (allCh X (k+1)) :=
  Sigma.desc (f := fun _ : idx X k => coeff) (fun p =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ (term p)))

def unpack (X : Type) [TopologicalSpace X] (k : ℕ) : raw X k →ₗ[ℤ] Group X :=
  (allCh X (k+1)).subtype.comp (readChain X k).hom

theorem unpack_mem (z : raw X k) : unpack X k z ∈ allCh X (k+1) :=
  ((readChain X k).hom z).property

theorem unpack_on (p : idx X k) (n : ℤ) :
    unpack X k ((inj p).hom n) = n • atom (chart X k p) := by
  have h : inj p ≫ readChain X k = ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ (term p)) :=
    Sigma.ι_comp_desc _ _
  exact congrArg (fun z : allCh X (k+1) => z.val) (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) n)

theorem unpack_on_one (p : idx X k) :
    unpack X k ((inj p).hom 1) = atom (chart X k p) := by rw [unpack_on,one_smul]

theorem raw_ext {E : Type} [AddCommGroup E] [Module ℤ E] {f g : raw X k →ₗ[ℤ] E}
    (h : ∀ p : idx X k, f ((inj p).hom 1) = g ((inj p).hom 1)) : f = g := by
  suffices e : ModuleCat.ofHom f = ModuleCat.ofHom g from ModuleCat.hom_ext_iff.mp e
  apply Sigma.hom_ext (f := fun _ : idx X k => coeff)
  intro p
  apply ModuleCat.hom_ext
  exact LinearMap.ext_ring (f := f.comp (inj p).hom) (g := g.comp (inj p).hom) (h p)

def pack (X : Type) [TopologicalSpace X] (k : ℕ) : Group X →ₗ[ℤ] raw X k :=
  Finsupp.linearCombination ℤ fun p : Cell X => if h : p.1 = k+1 then
    (inj ((chart X k).symm (h ▸ p.2))).hom 1 else 0

theorem pack_on (p : C(Dm (k+1),X)) :
    pack X k (atom p) = (inj ((chart X k).symm p)).hom 1 := by
  unfold pack atom one
  rw [Finsupp.linearCombination_single,(raw X k).isModule.one_smul]
  simp

theorem pack_unpack (z : raw X k) : pack X k (unpack X k z) = z := by
  have h : (pack X k).comp (unpack X k) = LinearMap.id := by
    apply raw_ext
    intro p
    simp only [LinearMap.comp_apply,LinearMap.id_apply]
    rw [unpack_on_one p,pack_on,Equiv.symm_apply_apply]
  exact DFunLike.congr_fun h z

theorem unpack_inj (X : Type) [TopologicalSpace X] (k : ℕ) :
    Function.Injective (unpack X k) := Function.LeftInverse.injective (pack_unpack (X := X) (k := k))

theorem unpack_surj {z : Group X} (h : z ∈ allCh X (k+1)) :
    ∃ y : raw X k, unpack X k y = z := by
  refine ⟨pack X k z,?_⟩
  apply VChain.Frame.onSp (u := (unpack X k).comp (pack X k)) (v := LinearMap.id) h
  rintro ⟨m,p⟩ ⟨_,e⟩
  change m = k + 1 at e
  subst m
  rw [sing_b]
  change unpack X k (pack X k (atom p)) = atom p
  rw [pack_on,unpack_on_one,Equiv.apply_symm_apply]

abbrev rawD (X : Type) [TopologicalSpace X] (k : ℕ) := ((mc X).d (k+1) k).hom

theorem d_on (p : idx X (k+1)) :
    rawD X k ((inj p).hom 1) =
      ∑ i : Fin (k+2), sign i • (inj ((ss X).δ i p)).hom 1 := by
  have h := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp ((ss X).ιChainComplex_d coeff p)) (1:ℤ)
  simp only [ModuleCat.hom_sum,ModuleCat.hom_zsmul,LinearMap.sum_apply] at h
  exact h

theorem unpack_d (z : raw X (k+1)) :
    bd X (unpack X (k+1) z) = unpack X k (rawD X k z) := by
  have h : (bd X).comp (unpack X (k+1)) = (unpack X k).comp (rawD X k) := by
    apply raw_ext
    intro p
    simp only [LinearMap.comp_apply]
    rw [unpack_on_one p,bd_atom,d_on p,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,unpack_on_one ((ss X).δ i p),chart_face]
  exact DFunLike.congr_fun h z

end
end VChain.Sing
#print axioms VChain.Sing.unpack_d

module

public import Transport
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.AlgebraicTopology.SingularSet

@[expose] public section

/-! Augmented integral singular chains with all ranks in a single free
module. The standard simplices here are precisely those of TopCat.toSSet. -/
namespace VChain.Sing
open Convexity VChain.Frame
noncomputable section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {k : ℕ}

abbrev Dm (k : ℕ) := StdSimplex ℝ (Fin k)

def faceMap (i : Fin (k+1)) : C(Dm k,Dm (k+1)) :=
  ⟨_,StdSimplex.continuous_map ℝ i.succAbove⟩

theorem face_swap (i : Fin (k+2)) (j : Fin (k+1)) :
    (faceMap (i.succAbove j)).comp (faceMap (j.predAbove i)) =
      (faceMap i).comp (faceMap j) := by
  ext x : 1
  simp only [ContinuousMap.comp_apply,faceMap,ContinuousMap.coe_mk,StdSimplex.map_map,
    Fin.succAbove_succAbove_succAbove_predAbove]

def sign {k : ℕ} (i : Fin k) := (-1:ℤ)^i.val

theorem sign_swap (i : Fin (k+2)) (j : Fin (k+1)) :
    sign i * sign j + sign (i.succAbove j) * sign (j.predAbove i) = 0 := by
  unfold sign
  rcases Fin.lt_or_le j.castSucc i with h|h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h,Fin.predAbove_of_castSucc_lt _ _ h]
    have he : i.val = (i.pred (by intro t; subst i; simp at h)).val + 1 := by simp; omega
    rw [Fin.val_castSucc]
    conv_lhs => lhs; lhs; rw [he,pow_succ]
    ring
  · rw [Fin.succAbove_of_le_castSucc _ _ h,Fin.predAbove_of_le_castSucc _ _ h,
      Fin.val_succ,Fin.coe_castPred,pow_succ]
    ring

theorem cancel {E : Type} [AddCommGroup E]
    (F : C(Dm k,Dm (k+2)) → E) :
    ∑ i : Fin (k+2), ∑ j : Fin (k+1),
      sign i • sign j • F ((faceMap i).comp (faceMap j)) = 0 := by
  rw [← Finset.sum_product',Finset.univ_product_univ]
  apply Finset.sum_ninvolution (fun p => (p.1.succAbove p.2,p.2.predAbove p.1))
  · rintro ⟨i,j⟩
    dsimp only
    rw [face_swap,smul_smul,smul_smul,← add_smul,sign_swap,zero_smul]
  · rintro ⟨i,j⟩ _ h
    exact Fin.succAbove_ne i j (congrArg Prod.fst h)
  · exact fun _ => Finset.mem_univ _
  · rintro ⟨i,j⟩
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
      (Fin.predAbove_predAbove_succAbove i j)

abbrev Cell (X : Type) [TopologicalSpace X] := Σ k, C(Dm k,X)
abbrev Group (X : Type) [TopologicalSpace X] := Cell X →₀ ℤ
def one (p : Cell X) : Group X := Finsupp.single p 1
def atom (f : C(Dm k,X)) := one ⟨k,f⟩

def extendCell {E : Type} [AddCommGroup E] (f : Cell X → E) : Group X →ₗ[ℤ] E :=
  Finsupp.basisSingleOne.constr ℤ f

@[simp] theorem extend_one {E : Type} [AddCommGroup E] (f : Cell X → E) (p : Cell X) :
    extendCell f (one p) = f p := by
  simpa only [Finsupp.coe_basisSingleOne,extendCell,one] using
    (Finsupp.basisSingleOne.constr_basis ℤ f p)

theorem cell_ext {E : Type} [AddCommGroup E] {f g : Group X →ₗ[ℤ] E}
    (h : ∀ k (p : C(Dm k,X)), f (atom p) = g (atom p)) : f = g := by
  apply Finsupp.basisSingleOne.ext
  rintro ⟨k,p⟩
  simpa only [Finsupp.coe_basisSingleOne,atom,one] using h k p

def bd (X : Type) [TopologicalSpace X] : Group X →ₗ[ℤ] Group X :=
  extendCell fun p => match p with
  | ⟨0,_⟩ => 0
  | ⟨k+1,f⟩ => ∑ i : Fin (k+1), sign i • atom (f.comp (faceMap i))

theorem bd_zero (p : C(Dm 0,X)) : bd X (atom p) = 0 := by simp [bd,atom]
theorem bd_atom (p : C(Dm (k+1),X)) :
    bd X (atom p) = ∑ i : Fin (k+1), sign i • atom (p.comp (faceMap i)) := by
  simp [bd,atom]

theorem bb (z : Group X) : bd X (bd X z) = 0 := by
  have h : (bd X).comp (bd X) = 0 := by
    apply cell_ext
    intro m p
    change bd X (bd X (atom p)) = 0
    match m with
    | 0 => rw [bd_zero,map_zero]
    | 1 => simp only [bd_atom,map_sum,map_smul,bd_zero,smul_zero,Finset.sum_const_zero]
    | k+2 =>
      rw [bd_atom,map_sum]
      simp only [map_smul,bd_atom,Finset.smul_sum,ContinuousMap.comp_assoc]
      exact cancel (fun a => atom (p.comp a))
  exact DFunLike.congr_fun h z

theorem dm_empty (x : Dm 0) : False := by
  obtain ⟨i⟩ := x.nonempty
  exact Fin.elim0 i

def voidMap (X : Type) [TopologicalSpace X] : C(Dm 0,X) := by
  letI : IsEmpty (Dm 0) := ⟨dm_empty⟩
  exact ⟨isEmptyElim,continuous_of_discreteTopology⟩

theorem void_eq (f : C(Dm 0,X)) : f = voidMap X := by
  ext x : 1
  exact (dm_empty x).elim

def imageOf (p : Cell X) : Set X := Set.range p.2
abbrev sing (X : Type) [TopologicalSpace X] : VChain.Frame where
  I := Cell X
  E := Group X
  b := Finsupp.basisSingleOne
  d := bd X
  r := Sigma.fst
  sub p q := imageOf p ⊆ imageOf q
  base := ⟨0,voidMap X⟩
  base0 := rfl
  uniq := by
    rintro ⟨k,f⟩ h
    change k = 0 at h
    subst k
    rw [void_eq f]
  dd := bb
  faces := by
    rintro ⟨k,f⟩
    simp only [Finsupp.coe_basisSingleOne]
    change bd X (atom f) ∈ _
    cases k with
    | zero => rw [bd_zero]; exact Submodule.zero_mem _
    | succ k =>
      rw [bd_atom]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      refine Submodule.subset_span ⟨⟨k,f.comp (faceMap i)⟩,⟨?_,rfl⟩,rfl⟩
      rintro _ ⟨x,rfl⟩
      exact ⟨faceMap i x,rfl⟩

@[simp] theorem sing_b (p : Cell X) : (sing X).b p = one p := by
  change (Finsupp.basisSingleOne : Module.Basis (Cell X) ℤ (Group X)) p = _
  simp [one]

theorem atom_mem {K : Set (Cell X)} {p : C(Dm k,X)} (h : (⟨k,p⟩ : Cell X) ∈ K) :
    atom p ∈ (sing X).ch K k := by
  rw [atom,← sing_b]
  exact gen h rfl

def move (f : C(X,Y)) : Group X →ₗ[ℤ] Group Y :=
  extendCell fun p => atom (f.comp p.2)

@[simp] theorem move_atom (f : C(X,Y)) (p : C(Dm k,X)) :
    move f (atom p) = atom (f.comp p) := extend_one _ _

theorem move_comp (f : C(X,Y)) (g : C(Y,Z)) (z : Group X) :
    move g (move f z) = move (g.comp f) z := by
  have h : (move g).comp (move f) = move (g.comp f) := by
    apply cell_ext
    intro k p
    simp [ContinuousMap.comp_assoc]
  exact DFunLike.congr_fun h z

@[simp] theorem move_id (z : Group X) : move (ContinuousMap.id X) z = z := by
  have h : move (ContinuousMap.id X) = LinearMap.id := by
    apply cell_ext
    intro k p
    simp
  exact DFunLike.congr_fun h z

theorem move_bd (f : C(X,Y)) (z : Group X) : bd Y (move f z) = move f (bd X z) := by
  have h : (bd Y).comp (move f) = (move f).comp (bd X) := by
    apply cell_ext
    intro k p
    cases k <;> simp [bd_zero,bd_atom,ContinuousMap.comp_assoc]
  exact DFunLike.congr_fun h z

theorem move_ch {K : Set (Cell X)} {L : Set (Cell Y)} {z : Group X}
    (f : C(X,Y)) (h : ∀ p ∈ K, (⟨p.1,f.comp p.2⟩ : Cell Y) ∈ L)
    (hz : z ∈ (sing X).ch K k) : move f z ∈ (sing Y).ch L k := by
  apply toSp (move f) hz
  rintro ⟨m,p⟩ ⟨hp,rfl⟩
  rw [sing_b]
  change move f (atom p) ∈ _
  rw [move_atom]
  exact atom_mem (h _ hp)

theorem move_map {K : Set (Cell X)} {L : Set (Cell Y)} (f : C(X,Y))
    (h : ∀ p ∈ K, (⟨p.1,f.comp p.2⟩ : Cell Y) ∈ L) :
    (sing X).MapOn K (sing Y) L (move f) where
  mem _ hp := move_ch f h (gen hp rfl)
  comm _ _ := move_bd _ _
  aug := by
    rw [sing_b,sing_b]
    change move f (atom (voidMap X)) = atom (voidMap Y)
    rw [move_atom,void_eq (f.comp (voidMap X))]

def inside (S : Set X) : Set (Cell X) := {p | imageOf p ⊆ S}

end
end VChain.Sing
#print axioms VChain.Sing.bb
#print axioms VChain.Sing.move_map

module
public import Deck
@[expose] public section

noncomputable section
namespace OB
open Finset Module
variable {V T I : Type} [Fintype V] [DecidableEq V] [Fintype T]

namespace Complex
variable (X : Complex V T)
def A : (T → ℤ) →ₗ[ℤ] cycles (univ : Finset V) where
  toFun x := ⟨X.boundary x, Submodule.sum_mem _ (fun t _ =>
    Submodule.smul_mem _ _ (X.col_mem (subset_univ _)))⟩
  map_add' x y := by
    apply Subtype.ext
    change X.boundary (x+y) = X.boundary x + X.boundary y
    simp only [boundary, Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' r x := by
    apply Subtype.ext
    change X.boundary (r • x) = r • X.boundary x
    simp only [boundary,Pi.smul_apply,smul_sum,smul_smul,smul_eq_mul]

theorem full_range : LinearMap.range (X.d univ) = LinearMap.range X.A := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨X.extend univ x,rfl⟩
  · rintro _ ⟨x,rfl⟩
    refine ⟨fun t => x t.val,?_⟩
    apply Subtype.ext
    change X.boundary (X.extend univ (fun t => x t.val)) = X.boundary x
    apply congrArg X.boundary; funext t; simp [extend]

end Complex

/-- E replaces one column per slot by a free input. c describes the change
of those columns in the cut basis. l selects those coefficients. -/
structure Cut (X : Complex V T) (d : I → ℕ) where
  E : (T → ℤ) ≃ₗ[ℤ] cycles (univ : Finset V)
  l : (T → ℤ) →ₗ[ℤ] (I → ℤ)
  right : Function.Surjective l
  c : (I → ℤ) →ₗ[ℤ] (T → ℤ)
  change : ∀ x, E.symm (X.A x) = x + c (l x)
  gain : ∀ a i, a i + l (c a) i = (d i : ℤ) * a i

namespace Cut
variable {X : Complex V T} {d : I → ℕ} (F : Cut X d)

theorem row (x : T → ℤ) (i : I) :
    F.l (F.E.symm (X.A x)) i = (d i : ℤ) * F.l x i := by
  rw [F.change, map_add, Pi.add_apply,F.gain]

include F in
theorem indep (pos : ∀ i, 0 < d i) : X.Indep := by
  intro x y h
  have he : X.A x = X.A y := Subtype.ext h
  have hl : F.l x = F.l y := by
    funext i
    apply mul_left_cancel₀ (show (d i : ℤ) ≠ 0 by exact_mod_cast (pos i).ne')
    rw [← F.row, ← F.row, he]
  apply add_right_cancel (b := F.c (F.l y))
  rw [← hl,← F.change,hl,← F.change,he]

def residue : cycles (univ : Finset V) →ₗ[ℤ] ((i : I) → ZMod (d i)) :=
  AddMonoidHom.toIntLinearMap {
    toFun z := fun i => (F.l (F.E.symm z) i : ZMod (d i))
    map_zero' := by ext; simp
    map_add' := by intro x y; ext; simp }

theorem onto : Function.Surjective F.residue := by
  intro y
  obtain ⟨t,ht⟩ := F.right (fun i => ((y i).cast : ℤ))
  refine ⟨F.E t,?_⟩
  funext i
  change (F.l (F.E.symm (F.E t)) i : ZMod (d i)) = _
  rw [F.E.symm_apply_apply, ht]
  exact ZMod.intCast_rightInverse _

theorem kernel : LinearMap.range X.A = LinearMap.ker F.residue := by
  ext z
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨x,rfl⟩
    funext i
    change (F.l (F.E.symm (X.A x)) i : ZMod (d i)) = 0
    rw [F.row,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_mul_right _ _
  · intro h
    have hv : ∀ i, (d i : ℤ) ∣ F.l (F.E.symm z) i := fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
    choose a ha using hv
    refine ⟨F.E.symm z - F.c a,?_⟩
    apply F.E.symm.injective
    have hl : F.l (F.E.symm z - F.c a) = a := by
      funext i
      rw [map_sub, Pi.sub_apply,ha,← F.gain]
      abel
    rw [F.change,hl,sub_add_cancel]

def homology : X.H univ ≃+ ((i : I) → ZMod (d i)) :=
  ((Submodule.quotEquivOfEq _ _ (X.full_range.trans F.kernel)).trans
    (LinearMap.quotKerEquivOfSurjective F.residue F.onto)).toAddEquiv

include F in
theorem tree [Fintype I] (pos : ∀ i, 0 < d i) : X.Tree := by
  let _ : ∀ i, NeZero (d i) := fun i => ⟨(pos i).ne'⟩
  exact ⟨F.indep pos,Finite.of_injective _ F.homology.injective⟩

def Readable := ∀ v : V, ∀ r : ℤ, r ≠ 0 → ∀ (x : T → ℤ) (y : cycles (univ : Finset V)),
  X.A x = r • y → (∀ t, v ∈ X.tri t → r ∣ x t) → ∀ i, r ∣ F.l x i

theorem detect (read : F.Readable) : X.Detect := by
  intro v r hr x y he ht
  have hc : y ∈ cycles (univ : Finset V) := by
    have H := (X.A x).property
    change X.boundary x ∈ cycles (univ : Finset V) at H
    rw [he] at H
    obtain ⟨a,b,_⟩ := H
    refine ⟨fun i j => ?_, fun i => ?_, by simp⟩
    · apply smul_right_injective ℤ hr
      dsimp only
      rw [smul_neg]
      exact a i j
    · apply smul_right_injective ℤ hr
      dsimp only
      rw [smul_zero, smul_sum]
      exact b i
  let z : cycles (univ : Finset V) := ⟨y,hc⟩
  have ha : X.A x = r • z := Subtype.ext he
  choose q hq using read v r hr x z ha ht
  have hl : F.l x = r • q := by funext i; exact hq i
  have H := F.change x
  rw [ha,map_smul,hl,map_smul] at H
  have hx : x = r • (F.E.symm z - F.c q) := by rw [smul_sub,H,add_sub_cancel_right]
  intro t
  exact ⟨_,congrFun hx t⟩
end Cut
end OB

module
public import SlotGroup
@[expose] public section

/-! Before adding an option, the free coordinate survives. -/
namespace SingleSlot
open Matrix
noncomputable section
variable {r : ℕ} (b : Fin r → ℕ)

def base : Matrix (K r) (Fin r) ℤ :=
  Matrix.of fun i j => if i = j.succ then (b j : ℤ) else 0

theorem same_base (a : Fin r → ℕ) (i : K r) (j : Fin r) :
    relation a b i j.castSucc = base b i j := permanent a b i j

@[simp] theorem zero_row (x : Fin r → ℤ) : ((base b).mulVecLin x) 0 = 0 := by
  simp [base,mulVec,dotProduct,fun i : Fin r => (Fin.succ_ne_zero i).symm]
@[simp] theorem succ_row (x : Fin r → ℤ) (i : Fin r) :
    ((base b).mulVecLin x) i.succ = (b i : ℤ)*x i := by
  simp [base,mulVec,dotProduct,ite_mul]

theorem base_independent (pos : ∀ i, 0 < b i) : Function.Injective (base b).mulVecLin := by
  intro x y he
  funext i
  apply mul_left_cancel₀ (show (b i : ℤ) ≠ 0 by exact_mod_cast (pos i).ne')
  rw [← succ_row,← succ_row,he]

def keep : (K r → ℤ) →ₗ[ℤ] ℤ × (∀ i, ZMod (b i)) :=
  AddMonoidHom.toIntLinearMap {
    toFun x := (x 0,fun i => (x i.succ : ZMod (b i)))
    map_zero' := by ext <;> simp
    map_add' := by intro x y; ext <;> simp }

theorem keep_surj : Function.Surjective (keep b) := by
  rintro ⟨u,v⟩
  refine ⟨Fin.cases u (fun i => ((v i).cast : ℤ)),Prod.ext rfl ?_⟩
  funext j
  change ((Fin.cases u (fun i => ((v i).cast : ℤ)) j.succ : ℤ) : ZMod (b j)) = v j
  rw [Fin.cases_succ]
  exact ZMod.intCast_rightInverse _

theorem keep_exact : (base b).mulVecLin.range = (keep b).ker := by
  ext y
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨x,rfl⟩
    refine Prod.ext (zero_row b x) ?_
    funext j
    change (((base b).mulVecLin x j.succ : ℤ) : ZMod (b j)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,succ_row]
    exact dvd_mul_right _ _
  · intro e
    have e₀ : y 0 = 0 := congrArg Prod.fst e
    have h (i : Fin r) : (b i : ℤ) ∣ y i.succ :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (congrArg Prod.snd e) i)
    choose x hx using h
    refine ⟨x,?_⟩
    funext j
    cases j using Fin.cases with
    | zero => rw [zero_row,e₀]
    | succ i => rw [succ_row,hx]

def base_coker : ((K r → ℤ) ⧸ (base b).mulVecLin.range) ≃+ ℤ × (∀ i, ZMod (b i)) :=
  ((Submodule.quotEquivOfEq _ _ (keep_exact b)).trans
    (LinearMap.quotKerEquivOfSurjective _ (keep_surj b))).toAddEquiv
end
end SingleSlot
#print axioms SingleSlot.base_independent
#print axioms SingleSlot.base_coker

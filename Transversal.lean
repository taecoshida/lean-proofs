module
public import Permanent
@[expose] public section

/-! Block systems, allowing a different length in each slot.
All choices have common permanent columns. -/
namespace SingleSlot
noncomputable section
variable {J : Type} {P Q : J → Type}
  [∀ j, AddCommGroup (P j)] [∀ j, AddCommGroup (Q j)]

def blocks (f : ∀ j, P j →ₗ[ℤ] Q j) : (∀ j, P j) →ₗ[ℤ] (∀ j, Q j) :=
  LinearMap.pi fun j => (f j).comp (LinearMap.proj j)

theorem blocks_inj {f : ∀ j, P j →ₗ[ℤ] Q j} (h : ∀ j, Function.Injective (f j)) :
    Function.Injective (blocks f) :=
  fun _ _ e => funext fun j => h j (congrFun e j)

def split_blocks (f : ∀ j, P j →ₗ[ℤ] Q j) :
    ((∀ j, Q j) ⧸ (blocks f).range) ≃+ (∀ j, Q j ⧸ (f j).range) :=
  let g := blocks (fun j => (f j).range.mkQ)
  have hs : Function.Surjective g := by
    intro x
    choose y hy using fun j => Submodule.Quotient.mk_surjective _ (x j)
    exact ⟨y,funext hy⟩
  have he : (blocks f).range = g.ker := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨y,rfl⟩
      exact funext fun j => (Submodule.Quotient.mk_eq_zero _).mpr ⟨y j,rfl⟩
    · intro hx
      have hw : ∀ j, x j ∈ (f j).range :=
        fun j => (Submodule.Quotient.mk_eq_zero _).mp (congrFun hx j)
      choose y hy using hw
      exact ⟨y,funext hy⟩
  ((Submodule.quotEquivOfEq _ _ he).trans (LinearMap.quotKerEquivOfSurjective _ hs)).toAddEquiv

def both (A B : J → Type) [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)] :
    (∀ j, A j × B j) ≃+ (∀ j, A j) × (∀ j, B j) where
  toFun x := (fun j => (x j).1,fun j => (x j).2)
  invFun x j := (x.1 j,x.2 j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable {I : Type} {r : J → ℕ} (b : ∀ j, Fin (r j) → ℕ)
  (a : I → ∀ j, Fin (r j) → ℕ)
abbrev Target (m : ∀ j, Fin (r j) → ℕ) := ∀ j, ∀ t, ZMod (m j t)

def common := blocks fun j => (base (b j)).mulVecLin
def chosen (s : J → I) := blocks fun j => (relation (a (s j) j) (b j)).mulVecLin

theorem unfilled (hp : ∀ j t, 0 < b j t) :
    Function.Injective (common b) ∧
    Nonempty (((∀ j, K (r j) → ℤ) ⧸ (common b).range) ≃+ (J → ℤ) × Target b) :=
  ⟨blocks_inj (fun j => base_independent (b j) (hp j)),
    ⟨((split_blocks (fun j => (base (b j)).mulVecLin)).trans
      (AddEquiv.piCongrRight (fun j => base_coker (b j)))).trans
        (both (fun _ => ℤ) (fun j => ∀ t, ZMod (b j t)))⟩⟩

theorem transversal (h : ∀ i j, Interlaced (a i j) (b j)) (hp : ∀ i j t, 0 < a i j t)
    (s : J → I) :
    Function.Injective (chosen b a s) ∧
    Nonempty (((∀ j, K (r j) → ℤ) ⧸ (chosen b a s).range) ≃+ Target (fun j => a (s j) j)) :=
  ⟨blocks_inj (fun j => independent (h (s j) j) (hp (s j) j)),
    ⟨(split_blocks (fun j => (relation (a (s j) j) (b j)).mulVecLin)).trans
      (AddEquiv.piCongrRight (fun j => coker (h (s j) j)))⟩⟩
end
end SingleSlot
#print axioms SingleSlot.unfilled
#print axioms SingleSlot.transversal

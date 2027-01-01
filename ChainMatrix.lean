module
public import Coker
@[expose] public section

/-! Coordinates on the actual faces and compatibility of the
integer incidence matrix with extension to an arbitrary field. -/
open Finset Module
open scoped Classical
namespace HomotopyTypes
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] (T : Set (Finset V)) (d : ℕ)

abbrev FacesOf := {G : Finset V // G ∈ T ∧ G.card = d}

def faceEval : chains T d →ₗ[ℤ] (FacesOf T d → ℤ) where
  toFun x G := x.val G.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coordinates : chains T d ≃ₗ[ℤ] (FacesOf T d → ℤ) :=
  LinearEquiv.ofBijective (faceEval T d) (by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      apply Subtype.ext
      funext G
      by_contra h
      exact h (congrFun hx ⟨G,x.property _ h⟩)
    · intro y
      let a : Finset V → ℤ := fun G => if h : G ∈ T ∧ G.card = d then y ⟨G,h⟩ else 0
      have ha : a ∈ chains T d := by
        intro G hg
        by_contra hs
        exact hg (by simp [a,hs])
      refine ⟨⟨a,ha⟩,?_⟩
      funext G
      change a G.val = _
      simp [a,G.property.1,G.property.2])

def faceBasis : Basis (FacesOf T d) ℤ (chains T d) := Basis.ofEquivFun (coordinates T d)

theorem basis_val (F : FacesOf T d) : (faceBasis T d F).val = cell F.val := by
  funext G
  by_cases hg : G ∈ T ∧ G.card = d
  · let p : FacesOf T d := ⟨G,hg⟩
    have he : (faceBasis T d).repr (faceBasis T d F) p = (faceBasis T d F).val G :=
      Basis.ofEquivFun_repr_apply (coordinates T d) _ _
    rw [← he,Basis.repr_self,Finsupp.single_apply]
    by_cases hh : F = p
    · subst F; simp [cell,p]
    have hn : G ≠ F.val := fun h => hh (Subtype.ext h.symm)
    simp [Ne.symm hh,cell,hn]
  have hn : G ≠ F.val := by rintro rfl; exact hg F.property
  have hz : (faceBasis T d F).val G = 0 := by
    by_contra ht; exact hg ((faceBasis T d F).property _ ht)
  simp [hz,cell,hn]

def incidenceMat : Matrix (FacesOf T d) (FacesOf T (d+1)) ℤ :=
  Matrix.of fun G F => boundary (cell F.val) G.val

variable {T}
theorem int_matrix (hT : IsComplex T) :
    LinearMap.toMatrix (faceBasis T (d+1)) (faceBasis T d) (topBoundary hT d) =
    incidenceMat T d := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (Basis.ofEquivFun (coordinates T d)).repr _ i = _
  rw [Basis.ofEquivFun_repr_apply]
  change boundary (faceBasis T (d+1) j).val i.val = boundary (cell j.val) i.val
  rw [basis_val]

theorem matrix_rank (hT : IsComplex T) (K : Type) [Field K] :
    ((incidenceMat T d).map (Int.cast : ℤ → K)).rank =
      finrank K ((topBoundary hT d).baseChange K).range := by
  let b := faceBasis T (d+1)
  let c := faceBasis T d
  have he : (incidenceMat T d).map (Int.cast : ℤ → K) =
      LinearMap.toMatrix (b.baseChange K) (c.baseChange K) ((topBoundary hT d).baseChange K) := by
    rw [← int_matrix d hT]
    ext i j
    simp [b,c,LinearMap.toMatrix_apply,← Algebra.algebraMap_eq_smul_one]
  rw [he,Matrix.rank_eq_finrank_range_toLin _ (c.baseChange K) (b.baseChange K),
    Matrix.toLin_toMatrix]
end
end HomotopyTypes
#print axioms HomotopyTypes.matrix_rank

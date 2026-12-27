import EightData
/-! A unimodular change of coordinates with one changed column.
The covering criterion checks every proper induced subcomplex at once. -/
namespace EightDeck
open OB Matrix Finset
noncomputable section
def coords : Star.Z V ≃ₗ[ℤ] (T → ℤ) :=
  (Star.coordinates (0:V)).trans (LinearEquiv.funCongrLeft ℤ ℤ index)
def table (X : Complex V T) : Matrix T T ℤ :=
  Matrix.of fun i j => X.column j (chord i).1 (chord i).2

theorem act (X : Complex V T) (x : T → ℤ) :
    coords (X.A x) = table X *ᵥ x := by
  funext i
  change X.boundary x (chord i).1 (chord i).2 = _
  simp [Complex.boundary,Finset.sum_apply,table,Matrix.mulVec,dotProduct,mul_comm]

def inverseEquiv (B E : Matrix T T ℤ) (hi : B * E = 1) :
    (T → ℤ) ≃ₗ[ℤ] (T → ℤ) :=
  LinearEquiv.ofLinearMap B.mulVecLin E.mulVecLin
    (by rw [← Matrix.mulVecLin_mul,hi, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul,mul_eq_one_comm.mp hi, Matrix.mulVecLin_one])

def update (v : T → ℤ) : Matrix T T ℤ :=
  1 + Matrix.of (fun i j => if j = 0 then v i else 0)

def cut (X : Complex V T) (D : ℕ) (B E : Matrix T T ℤ) (v : T → ℤ)
    (hi : B * E = 1) (hc : B * table X = update v) (hv : 1 + v 0 = (D : ℤ)) :
    Cut X (fun _ : Unit => D) where
  E := (coords.trans (inverseEquiv B E hi)).symm
  l := { toFun := fun x _ => x 0, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  right := fun y => ⟨fun _ => y (), by funext i; cases i; rfl⟩
  c := { toFun := fun a i => v i * a ()
         map_add' := by intro a b; funext i; exact mul_add _ _ _
         map_smul' := by
           intro r a; funext i
           change v i * (r * a ()) = r * (v i * a ())
           ring }
  change := by
    intro x
    change B *ᵥ coords (X.A x) = x + fun i => v i * x 0
    rw [act,mulVec_mulVec,hc,update,add_mulVec,one_mulVec]
    congr 1
    funext i
    simp [mulVec,dotProduct,ite_mul]
  gain := by
    intro a i; cases i
    change a () + v 0 * a () = (D:ℤ) * a ()
    rw [← hv,add_mul,one_mul]

theorem readable (X : Complex V T) (D : ℕ) (B E : Matrix T T ℤ) (v : T → ℤ)
    (hi : B * E = 1) (hc : B * table X = update v) (hv : 1 + v 0 = (D : ℤ))
    (cover : D = 1 ∨ ∀ u : V, ∃ t : T, u ∈ X.tri t ∧ (v t = 1 ∨ v t = -1)) :
    (cut X D B E v hi hc hv).Readable := by
  let F := cut X D B E v hi hc hv
  intro u r _ x y he ht i
  change r ∣ x 0
  rcases cover with h|h
  · subst D
    have k := F.row x ()
    rw [he,map_smul,map_smul,Pi.smul_apply,smul_eq_mul,Nat.cast_one,one_mul] at k
    exact ⟨_,k.symm⟩
  · obtain ⟨t,hu,hv'⟩ := h u
    have k := F.change x
    rw [he,map_smul] at k
    have kk : r * F.E.symm y t = x t + v t * x 0 := congrFun k t
    obtain ⟨b,hb⟩ := ht t hu
    rcases hv' with e|e
    · refine ⟨F.E.symm y t - b,?_⟩
      rw [mul_sub,kk,← hb,e]; ring
    · refine ⟨b - F.E.symm y t,?_⟩
      rw [mul_sub,kk,← hb,e]; ring
end
end EightDeck
#print axioms EightDeck.readable

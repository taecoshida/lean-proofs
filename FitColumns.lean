module
public import FitMatrices
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
open HomotopyTypes.Blocks Registers
namespace Script
variable {R U W I J : Type} {m n k l : ℕ}
open SingleSlot
open SingleSlot.Quantitative
variable (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ)

def weights (j : Fin k) (t : K l) (i : I) := (SingleSlot.w (a i j) (b j) t).toNat

theorem entry (hi : ∀ i j, Interlaced (a i j) (b j)) (ha : ∀ i j t, 0 < a i j t)
    (c : Labels k l I) (j : Fin k) (t : K l) :
    SingleSlot.columns b a c j t = matrix b (weights b a) c (j,t) := by
  rcases c with ⟨u,v⟩|⟨u,i⟩
  · rw [first_vector]
    by_cases h : j = u <;> simp [atom,matrix,basis,Pi.single_apply,h]
  change _ = matrix b (weights b a) (out l u i) (j,t)
  rw [last_vector b a hi ha,coeff]
  by_cases h : j = u <;> simp [weights,atom,Pi.single_apply,h]

variable [Fintype I]
theorem fit_model {d N : ℕ} (hd : 2 ≤ d) (hn : d+4 ≤ n)
    (hs : Space n (min d (n-d-2)) (Registers.w (Fintype.card I)) N)
    (hi : ∀ i j, Interlaced (a i j) (b j)) (ha : ∀ i j t, 0 < a i j t)
    (hc : cost b (weights b a) ≤ N) :
    ∃ (Z : Faces n) (g : Labels k l I → Finset (Fin n)),
      Model d (k*(l+1)) (SingleSlot.columns b a) Z g := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨M,⟨p⟩⟩ := realize b (weights b a) hd hn hs hc
  let f : Lattice k l ≃ₗ[ℤ] (Addr k l → ℤ) :=
    { toFun := fun x z => x z.1 z.2
      invFun := fun x j u => x (j,u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e := (Pi.basisFun ℤ (Addr k l)).map f.symm
  have he (j : Fin k) (u : K l) : e (j,u) = atom j u := by
    simp only [e,Module.Basis.map_apply,Pi.basisFun_apply]
    ext i t
    change (Pi.single (j,u) 1 : Fin k × K l → ℤ) (i,t) = _
    by_cases h : i = j <;> simp [atom,Pi.single_apply,h]
  have hv (c : Labels k l I) :
      SingleSlot.columns b a c = ∑ u, matrix b (weights b a) c u • e u := by
    funext j t
    rw [entry b a hi ha]
    simp [Fintype.sum_prod_type,he,atom,Pi.single_apply,ite_apply]
  have hx := p.model e (SingleSlot.columns b a) hv (by omega) (by omega)
  simp only [Addr,K,Fintype.card_prod,Fintype.card_fin] at hx
  exact ⟨_,_,hx⟩
end Script
end Film
end
#print axioms Film.Script.fit_model

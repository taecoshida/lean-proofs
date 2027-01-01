module
public import ShortArrays
@[expose] public section

open Finset HomotopyTypes HomotopyTypes.Blocks Layers Triangular
namespace SingleSlot.Quantitative
noncomputable section
variable {I : Type} {d n k l : ℕ}

theorem rack (hk : 0 < k) (l : ℕ) :
    ∃ D : Net (Lattice k l) (k*(l+1)), D.below (k*(l+1)+4) ∧
      D.has 0 ∧ ∀ j : Fin k, ∀ u : K l, D.has (atom j u) := by
  let e : Fin k × K l ≃ Fin (k*(l+1)) := finProdFinEquiv
  let f : Lattice k l ≃ₗ[ℤ] (Fin k × K l → ℤ) :=
    { toFun := fun x z => x z.1 z.2
      invFun := fun x j u => x (j,u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let B := ((Pi.basisFun ℤ (Fin k × K l)).map f.symm).reindex e
  obtain ⟨D,hn,hu⟩ := bounded_initial B
  have have_atom (j : Fin k) (u : K l) : D.has (atom j u) := by
    have eq : B (e (j,u)) = atom j u := by
      simp only [B,Module.Basis.reindex_apply,e.symm_apply_apply,Module.Basis.map_apply,
        Pi.basisFun_apply]
      ext a b
      change (Pi.single (j,u) 1 : Fin k × K l → ℤ) (a,b) = _
      by_cases h : a = j <;> simp [atom,Pi.single_apply,h]
    rw [← eq]
    exact hu _
  have hh := have_atom ⟨0,hk⟩ 0
  obtain ⟨F,hf,hb,p,hp,_,hz⟩ := Net.fresh_step hn hh hh
  rw [sub_self] at hz
  exact ⟨F,hb,⟨p,hp,hz⟩,fun j u => (have_atom j u).keep hf⟩

theorem limits {a b : Fin l → ℕ} (h : Interlaced a b) (ha : ∀ i, 0 < a i)
    (i : K l) : 0 < w a b i ∧ (w a b i).toNat ≤ orders a i := by
  induction i using Fin.reverseInduction with
  | last => simp
  | cast j ih =>
    rw [w_step,before]
    have hp := h.pos j
    have hl := Nat.le_of_dvd (ha j) (h.first j)
    have hu : (w a b j.succ).toNat ≤ b j := ih.2.trans (Nat.le_of_dvd hp (h.next j))
    have hr : 0 < a j / b j := Nat.div_pos hl hp
    have hx : 0 < w a b j.succ := ih.1
    constructor
    · unfold ratio; positivity
    rw [← Int.toNat_of_nonneg hx.le, ratio, ← Nat.cast_mul, Int.toNat_natCast]
    exact (Nat.mul_le_mul_left _ hu).trans (by rw [mul_comm];exact Nat.mul_div_le _ _)

def charge (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ) : Labels k l I → ℕ
  | .inl (j,t) => 12 * Nat.log 2 (b j t)
  | .inr (j,i) => ∑ t : K l, (12 * Nat.log 2 (orders (a i j) t) + 6)

theorem first_vector (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ)
    (j : Fin k) (t : Fin l) :
    columns b a (.inl (j,t)) = b j t • atom j t.succ := by
  funext u
  change (base (b u)).mulVecLin (atom j t u) = _
  by_cases he : u = j
  · subst u
    ext i
    simp [atom,Matrix.mulVec,dotProduct,base,Pi.single_apply,Matrix.of_apply]
  simp [atom,he]

theorem last_vector (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ)
    (h : ∀ i j, Interlaced (a i j) (b j)) (ha : ∀ i j t, 0 < a i j t)
    (j : Fin k) (i : I) :
    columns b a (.inr (j,i)) = ∑ t : K l, (w (a i j) (b j) t).toNat • atom j t := by
  funext u
  change (relation (a i u) (b u)).mulVecLin (atom j (Fin.last l) u) = _
  by_cases he : u = j
  · subst u
    ext t
    simp [atom,Matrix.mulVec,dotProduct,Pi.single_apply,
      (limits (h i j) (ha i j) t).1.le]
  simp [atom,he]

theorem build_vectors (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ)
    (h : ∀ i j, Interlaced (a i j) (b j)) (ha : ∀ i j t, 0 < a i j t)
    (D : Net (Lattice k l) (k*(l+1))) (hz : D.has 0)
    (hat : ∀ j : Fin k, ∀ u : K l, D.has (atom j u)) (c : Labels k l I) :
    D.makes (columns b a c) (charge b a c) := by
  rcases c with ⟨j,t⟩|⟨j,i⟩
  · rw [first_vector]; exact Net.binary hz (hat j _) _
  rw [last_vector b a h ha,charge]
  exact Net.accumulate _ _ _ (fun t => (Net.binary hz (hat j t) _).pad
    (Nat.mul_le_mul_left _ (Nat.log_mono_right (limits (h i j) (ha i j) t).2))) hz

end
end SingleSlot.Quantitative
#print axioms SingleSlot.Quantitative.rack
#print axioms SingleSlot.Quantitative.build_vectors

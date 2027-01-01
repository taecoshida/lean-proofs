module
public import Circuit
@[expose] public section

noncomputable section
namespace OB.Circuit
open Finset
variable {V T I J : Type} [Fintype V] [LinearOrder V] [DecidableEq V] [Fintype T]
  [DecidableEq T] [Fintype I] {X : Complex V T} {d : I → ℕ}

structure Plan (X : Complex V T) (d : I → ℕ) where
  root : V
  idx : T ≃ Star.Chord root
  stage : T → ℕ
  close : I ↪ T
  L : (T → ℤ) →ₗ[ℤ] Z V
  tri : Pivot.Eliminable ((Pivot.reindex root idx).toLinearMap.comp L) stage
  unchanged : ∀ t, (∀ i, close i ≠ t) → L (Pivot.col t) = X.A (Pivot.col t)
  len : I → ℕ
  bound : ∀ i, d i < 2^(len i)
  chain : ∀ i, Chain X close (len i) (d i)
    (L (Pivot.col (close i))) (X.A (Pivot.col (close i)))
  paths : ∀ v i, Probe X v (close i)

variable (P : Plan X d)
def basis := Pivot.basis P.root P.idx P.L P.tri
def row (i : I) : Z V →ₗ[ℤ] ℤ where
  toFun z := (basis P).symm z (P.close i)
  map_add' x y := by rw [map_add,Pi.add_apply]
  map_smul' r x := by rw [map_smul,Pi.smul_apply]; rfl

omit [Fintype I] in
theorem entry (i : I) (t : T) :
    row P i (P.L (Pivot.col t)) = if P.close i = t then 1 else 0 := by
  change (basis P).symm (basis P (Pivot.col t)) (P.close i) = _
  rw [LinearEquiv.symm_apply_apply]
  simp [Pivot.col,Pi.single_apply]

omit [Fintype I] in
theorem kills (i : I) : Kills X P.close (row P i) := by
  intro t ht
  rw [← P.unchanged t ht,entry,ite_eq_right (ht i)]

theorem total (a : I → ℤ) (i : I) :
    row P i (X.A (Rows.sectionMap P.close a)) = (d i : ℤ) * a i := by
  classical
  have e : Rows.sectionMap P.close a = ∑ j, a j • Pivot.col (P.close j) := by
    funext t
    simp [Rows.sectionMap,Pivot.col,Pi.single_apply,eq_comm]
  rw [e,map_sum,map_sum,sum_eq_single_of_mem i (mem_univ i)]
  · rw [map_smul,map_smul,Digit.decode (value (kills P i) (P.chain i)),entry]
    simp [mul_comm]
  · intro j _ hj
    rw [map_smul,map_smul,Digit.decode (value (kills P i) (P.chain j)),entry,
      ite_eq_right (fun he => hj (P.close.injective he).symm),mul_zero,smul_zero]

def checked : Local X d where
  root := P.root
  idx := P.idx
  stage := P.stage
  close := P.close
  L := P.L
  tri := P.tri
  unchanged := P.unchanged
  len := P.len
  paths := P.paths
  out a i := by
    obtain ⟨z,h⟩ := Digit.exists_output _ _ (a i) (P.bound i)
    change Digit.Output _ _ _ (row P i (X.A (Rows.sectionMap P.close a)))
    rw [total,← Digit.decode h]
    exact h
end OB.Circuit

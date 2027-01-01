module
public import SlotData
@[expose] public section

/-! Explicit triangular unimodular operations. No prime-by-prime argument is needed. -/
namespace SingleSlot
open Matrix Finset
variable {r : ℕ} {a b : Fin r → ℕ}

theorem upper (a b : Fin r → ℕ) : (rows a b).det = 1 := by
  have h : (rows a b).IsUpperTriangular := by
    intro i j hj
    change j < i at hj
    cases i using Fin.lastCases with
    | last => simp [rows,hj.ne]
    | cast k =>
      have ne : j ≠ k.succ := ne_of_lt (hj.trans (show k.castSucc < k.succ from Fin.castSucc_lt_succ))
      simp [rows,hj.ne,ne]
  rw [det_of_isUpperTriangular h]
  apply prod_eq_one
  intro i _
  cases i using Fin.lastCases with
  | last => simp [rows]
  | cast k => simp [rows,(show k.castSucc < k.succ from Fin.castSucc_lt_succ).ne]

theorem lower (a b : Fin r → ℕ) : (cols a b).det = (-1)^r := by
  have h : (cols a b).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    cases j using Fin.lastCases with
    | last => simp [cols,hij.ne]
    | cast k =>
      have ne : i ≠ k.succ := ne_of_lt (hij.trans (show k.castSucc < k.succ from Fin.castSucc_lt_succ))
      simp [cols,hij.ne,ne]
  rw [det_of_isLowerTriangular _ h,Fin.prod_univ_castSucc]
  have he (i : Fin r) : cols a b i.castSucc i.castSucc = -1 := by
    simp [cols,(show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne]
  simp only [he,prod_const,card_univ,Fintype.card_fin]
  simp [cols]

theorem normalized (h : Interlaced a b) (i : K r) (j : Fin r) :
    (rows a b * relation a b) i j.castSucc =
      (if i = j.succ then (b j : ℤ) else 0) - (if i = j.castSucc then (a j : ℤ) else 0) := by
  cases i using Fin.lastCases with
  | last => simp [rows_last,(Fin.castSucc_lt_last j).ne']
  | cast k =>
    rw [rows_step,permanent,permanent]
    congr 1
    by_cases e : k = j
    · subst k
      simpa [ratio] using congrArg (Nat.cast : ℕ → ℤ) (Nat.div_mul_cancel (h.first j))
    · simp [e]

theorem factor (h : Interlaced a b) :
    rows a b * relation a b = diag a * cols a b := by
  ext i j
  rw [diag,diagonal_mul]
  cases j using Fin.lastCases with
  | last =>
    cases i using Fin.lastCases with
    | last => simp [rows_last,cols]
    | cast k => rw [rows_step,special,special,w_step]; simp [cols]
  | cast j =>
    rw [normalized h]
    simp only [cols,of_apply,Fin.lastCases_castSucc,mul_sub,mul_ite,mul_zero,mul_one]
    have hb : (orders a j.succ : ℤ) * ↑(b j / orders a j.succ) = b j := by
      exact_mod_cast Nat.mul_div_cancel' (h.next j)
    split_ifs with e f g <;> subst_vars <;> simp_all only [before]

theorem smith (h : Interlaced a b) :
    ∃ U V : Mat r, IsUnit U.det ∧ IsUnit V.det ∧
      U * relation a b * V = diagonal (fun i => (orders a i : ℤ)) := by
  have hc : IsUnit (cols a b).det := by
    rw [lower]
    exact (isUnit_one.neg).pow _
  refine ⟨rows a b,(cols a b)⁻¹,by rw [upper]; exact isUnit_one,?_,?_⟩
  · refine isUnit_iff_dvd_one.mpr ⟨(cols a b).det,?_⟩
    rw [← det_mul,nonsing_inv_mul _ hc,det_one]
  · rw [factor h,mul_assoc,mul_nonsing_inv _ hc,mul_one]
    rfl
end SingleSlot
#print axioms SingleSlot.factor
#print axioms SingleSlot.smith

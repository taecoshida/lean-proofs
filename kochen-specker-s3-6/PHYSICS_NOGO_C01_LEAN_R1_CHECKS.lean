/-
PHYSICS-NOGO-C01-LEAN-001 R1 — sanity checks of the definitions and axiom report.
-/
import PHYSICS_NOGO_C01_LEAN_R1_TREE

open Matrix

namespace KSProbe.Checks

/-! ## The set `S₃(6)` and the KS condition are not trivial -/

theorem mem_S36_of (v : Fin 3 → ℤ) (hv : (fun i => (v i : ℚ)) ≠ 0) (hp : Primitive v) (a b : ℕ)
    (h : v ⬝ᵥ v = 2 ^ a * 3 ^ b) : Projectivization.mk ℚ (fun i => (v i : ℚ)) hv ∈ S36 :=
  ⟨v, hv, hp, rfl, a, b, h⟩

theorem primitive_of_one {v : Fin 3 → ℤ} (i : Fin 3) (h : v i = 1) : Primitive v :=
  fun _ hd => isUnit_of_dvd_one (h ▸ hd i)

/-- Coordinate directions. -/
def e (i : Fin 3) : Fin 3 → ℤ := Pi.single i 1

theorem e_ne (i : Fin 3) : (fun j => (e i j : ℚ)) ≠ 0 := by
  intro h
  have := congrFun h i
  simp [e] at this

theorem e_mem (i : Fin 3) : Projectivization.mk ℚ _ (e_ne i) ∈ S36 :=
  mem_S36_of _ _ (primitive_of_one i (by simp [e])) 0 0 (by simp [e])

/-- `[(1,1,1)]` lies in `S₃(6)` (norm 3). -/
theorem diag_mem (h : (fun i => ((![1, 1, 1] : Fin 3 → ℤ) i : ℚ)) ≠ 0) :
    Projectivization.mk ℚ _ h ∈ S36 :=
  mem_S36_of _ _ (primitive_of_one 0 rfl) 0 1 (by decide)

/-- `[(1,2,0)]` does not lie in `S₃(6)` (norm 5). -/
theorem not_mem (h : (![1, 2, 0] : Fin 3 → ℚ) ≠ 0) : Projectivization.mk ℚ _ h ∉ S36 := by
  rintro ⟨v, hv, hp, heq, a, b, hab⟩
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff ℚ _ _ h hv).1 heq
  have h0 := congrFun ht 0
  have h1 := congrFun ht 1
  have h2 := congrFun ht 2
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at h0 h1 h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  have e2 : v 2 = 0 := by
    have hz := t.ne_zero
    have : (v 2 : ℚ) = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hz
      · exact h
    exact_mod_cast this
  have e1 : v 1 = 2 * v 0 := by
    have hz := t.ne_zero
    have : (t : ℚ) * (v 1 : ℚ) = t * (2 * v 0) := by rw [h1, mul_left_comm, h0]; norm_num
    have := mul_left_cancel₀ hz this
    exact_mod_cast this
  have hu : IsUnit (v 0) := hp _ fun i => by
    fin_cases i
    · exact dvd_rfl
    · exact ⟨2, by simp [e1, mul_comm]⟩
    · exact ⟨0, by simp [e2]⟩
  have hsq : v 0 * v 0 = 1 := by
    rcases Int.isUnit_iff.1 hu with h | h <;> rw [h] <;> rfl
  have h5 : (5 : ℤ) = 2 ^ a * 3 ^ b := by
    rw [← hab]
    simp only [dotProduct, Fin.sum_univ_three, e1, e2]
    linear_combination (-5) * hsq
  have hd : (5 : ℤ) ∣ 2 ^ a * 3 ^ b := ⟨1, by rw [← h5]; rfl⟩
  have p5 : Prime (5 : ℤ) := by norm_num
  rcases p5.dvd_or_dvd hd with h | h
  · exact absurd (p5.dvd_of_dvd_pow h) (by decide)
  · exact absurd (p5.dvd_of_dvd_pow h) (by decide)

theorem e_orth {i j : Fin 3} (h : i ≠ j) :
    Projectivization.orthogonal (Projectivization.mk ℚ _ (e_ne i))
      (Projectivization.mk ℚ _ (e_ne j)) := by
  rw [Projectivization.orthogonal_mk]
  revert i j
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [e, dotProduct, Fin.sum_univ_three]

/-- Constant maps do not satisfy the condition in T1, so the condition is not vacuous. -/
theorem const_not_coloring (x : Fin 2) :
    ¬ ∀ u v w : S36, Projectivization.orthogonal u.1 v.1 → Projectivization.orthogonal u.1 w.1 →
      Projectivization.orthogonal v.1 w.1 → (x : ℕ) + (x : ℕ) + (x : ℕ) = 1 := by
  intro h
  have := h ⟨_, e_mem 0⟩ ⟨_, e_mem 1⟩ ⟨_, e_mem 2⟩ (e_orth (by decide)) (e_orth (by decide))
    (e_orth (by decide))
  omega

/-- Without the hypothesis `∃ i, ξ i = false`, Lemma 4.7 would be false. -/
theorem lemma_4_7_needs_hypothesis :
    ¬ ∀ (d : Fin 4) (ξ : Fin 3 → Bool),
      ∃ f : SO3 → Bool, IsKS Octa f ∧ ∀ i, f (sK d i) = ξ i := by
  intro h
  obtain ⟨i, hi⟩ := (extends_to_Octa_iff 0 _).1 (h 0 fun _ => true)
  exact Bool.noConfusion hi

end KSProbe.Checks

/-! ## Axioms -/
open KSProbe
#print axioms isKS_iff_kleinFour
#print axioms T1Statement_of_isKS_Gam
#print axioms card_Octa
#print axioms card_Kline
#print axioms card_Dih
#print axioms tableO
#print axioms tableD
#print axioms isKS_Octa_iff
#print axioms sK_spec
#print axioms invol_Kline_iff
#print axioms Octa_inf_Dih
#print axioms lemma_4_6
#print axioms lemma_4_7
#print axioms lemma_4_8
#print axioms extends_to_Octa_iff
#print axioms lemma_3_8
#print axioms lemma_5_2
#print axioms lemma_5_2_bfs
#print axioms edgeGroup_eq
#print axioms prop_5_3
#print axioms prop_5_3_bfs
#print axioms global_coloring
#print axioms kleinFour_fixes_vertex
#print axioms ArithmeticTree.localData
#print axioms isKS_Gam_of_arithmeticTree
#print axioms T1Statement_of_arithmeticTree
#print axioms KSProbe.Checks.not_mem
#print axioms KSProbe.Checks.const_not_coloring
#print axioms KSProbe.Checks.lemma_4_7_needs_hypothesis

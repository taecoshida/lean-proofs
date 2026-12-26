/-
PHYSICS-NOGO-C01-LEAN-001 R2 — false variants and sanity checks.

These are tests of the definitions and of the hypotheses used in the proof.  They are not part
of the proof of T1.  The R1 checks are in `PHYSICS_NOGO_C01_LEAN_R1_CHECKS.lean`.
-/
import PHYSICS_NOGO_C01_LEAN_R1_CHECKS
import PHYSICS_NOGO_C01_LEAN_R2_MAIN

open Matrix SimpleGraph

namespace KSProbe.Checks2

/-! ## 1. The same statement for a larger set of directions is false

Replacing `2^a 3^b` by `2^a 3^b 5^c` gives a set that is not Kochen–Specker colorable.
The proof evaluates a refutation tree on directions with coordinates in `{0, ±1, ±2}`. -/

/-- The statement of T1 for an arbitrary set of directions. -/
def StatementFor (S : Set Dir) : Prop :=
  ∃ c : S → Fin 2, ∀ u v w : S,
    Projectivization.orthogonal u.1 v.1 → Projectivization.orthogonal u.1 w.1 →
    Projectivization.orthogonal v.1 w.1 → (c u : ℕ) + (c v : ℕ) + (c w : ℕ) = 1

theorem statementFor_S36 : StatementFor S36 ↔ T1Statement := Iff.rfl

/-- `S₃(30)`: norms `2^a 3^b 5^c`. -/
def S30 : Set Dir :=
  {p | ∃ (v : Fin 3 → ℤ) (hv : (fun i => (v i : ℚ)) ≠ 0), Primitive v ∧
      p = Projectivization.mk ℚ (fun i => (v i : ℚ)) hv ∧
      ∃ a b c : ℕ, v ⬝ᵥ v = 2 ^ a * 3 ^ b * 5 ^ c}

theorem S36_subset_S30 : S36 ⊆ S30 := by
  rintro p ⟨v, hv, h1, h2, a, b, h⟩
  exact ⟨v, hv, h1, h2, a, b, 0, by rw [h]; ring⟩

abbrev V3 := ℤ × ℤ × ℤ

def vec (v : V3) : Fin 3 → ℤ := ![v.1, v.2.1, v.2.2]

def dot (u v : V3) : ℤ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Decidable test for primitive vectors with norm `2^a 3^b 5^c`, `a, b, c < 5`. -/
def good (v : V3) : Bool :=
  Int.gcd (Int.gcd v.1 v.2.1) v.2.2 == 1 &&
  decide (∃ a : Fin 5, ∃ b : Fin 5, ∃ c : Fin 5, dot v v = 2 ^ a.1 * 3 ^ b.1 * 5 ^ c.1)

def goodTriple (u v w : V3) : Bool :=
  good u && good v && good w && dot u v == 0 && dot u w == 0 && dot v w == 0

/-- Refutation trees: `s` splits on the value of a direction, `t` closes a branch in which an
orthogonal triple has three values `0`, and `p` one in which it has two values `1`. -/
inductive Ref where
  | t (u v w : V3)
  | p (u v w : V3)
  | s (u : V3) (r₁ r₀ : Ref)

def Ref.check : Ref → List (V3 × Bool) → Bool
  | .t u v w, a => goodTriple u v w && a.contains (u, false) && a.contains (v, false) &&
      a.contains (w, false)
  | .p u v w, a => goodTriple u v w && a.contains (u, true) && a.contains (v, true)
  | .s u r₁ r₀, a => r₁.check ((u, true) :: a) && r₀.check ((u, false) :: a)

theorem Ref.sound (b : V3 → Bool)
    (hb : ∀ u v w, goodTriple u v w = true →
      (b u).toNat + (b v).toNat + (b w).toNat = 1) :
    ∀ (r : Ref) (a : List (V3 × Bool)), (∀ x ∈ a, b x.1 = x.2) → r.check a = false := by
  intro r
  induction r with
  | t u v w =>
    intro a ha
    by_contra hcon
    simp only [Ref.check, Bool.not_eq_false, Bool.and_eq_true, List.contains_iff_mem] at hcon
    obtain ⟨⟨⟨h, h1⟩, h2⟩, h3⟩ := hcon
    have := hb u v w h
    rw [ha _ h1, ha _ h2, ha _ h3] at this
    simp at this
  | p u v w =>
    intro a ha
    by_contra hcon
    simp only [Ref.check, Bool.not_eq_false, Bool.and_eq_true, List.contains_iff_mem] at hcon
    obtain ⟨⟨h, h1⟩, h2⟩ := hcon
    have := hb u v w h
    rw [ha _ h1, ha _ h2] at this
    simp only [Bool.toNat_true] at this
    omega
  | s u r₁ r₀ ih₁ ih₀ =>
    intro a ha
    simp only [Ref.check]
    cases h : b u with
    | true =>
      rw [ih₁ ((u, true) :: a) (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [h, ha x hx])]
      rfl
    | false =>
      rw [ih₀ ((u, false) :: a) (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [h, ha x hx])]
      simp

/-- Found by computer search; its correctness is checked by `Ref.check` in the Lean kernel. -/
def refutation : Ref :=
  (.s (0,0,1) (.s (0,1,0) (.p (0,0,1) (0,1,0) (1,0,0)) (.s (1,-1,0) (.p (0,0,1) (1,-1,0)
  (1,1,0)) (.s (1,0,0) (.p (0,0,1) (1,0,0) (0,1,0)) (.s (1,1,0) (.p (0,0,1) (1,1,0) (1,-1,0))
  (.s (0,1,-1) (.s (0,1,1) (.p (0,1,-1) (0,1,1) (1,0,0)) (.s (1,-1,-1) (.p (0,1,-1) (1,-1,-1)
  (2,1,1)) (.s (1,1,1) (.p (0,1,-1) (1,1,1) (2,-1,-1)) (.s (1,-1,2) (.s (2,0,-1) (.p (1,-1,2)
  (2,0,-1) (1,5,2)) (.s (1,0,2) (.s (2,1,-1) (.p (1,0,2) (2,1,-1) (2,-5,-1)) (.s (1,-1,1) (.s
  (1,0,-1) (.p (1,-1,1) (1,0,-1) (1,2,1)) (.s (1,0,1) (.s (1,1,-1) (.p (1,0,1) (1,1,-1)
  (1,-2,-1)) (.s (2,-1,1) (.s (1,0,-2) (.p (2,-1,1) (1,0,-2) (2,5,1)) (.s (2,0,1) (.s (1,1,-2)
  (.p (2,0,1) (1,1,-2) (1,-5,-2)) (.t (1,-1,0) (1,1,-2) (1,1,1))) (.t (0,1,0) (1,0,-2)
  (2,0,1)))) (.t (0,1,1) (1,1,-1) (2,-1,1)))) (.t (0,1,0) (1,0,-1) (1,0,1)))) (.t (0,1,1)
  (1,-1,1) (2,1,-1)))) (.t (0,1,0) (1,0,2) (2,0,-1)))) (.t (1,-1,-1) (1,-1,2) (1,1,0)))))) (.s
  (0,1,1) (.s (1,-1,1) (.p (0,1,1) (1,-1,1) (2,1,-1)) (.s (1,1,-1) (.p (0,1,1) (1,1,-1)
  (2,-1,1)) (.s (1,-1,-2) (.s (2,0,1) (.p (1,-1,-2) (2,0,1) (1,5,-2)) (.s (1,0,-2) (.s (2,1,1)
  (.p (1,0,-2) (2,1,1) (2,-5,1)) (.s (1,-1,-1) (.s (1,0,1) (.p (1,-1,-1) (1,0,1) (1,2,-1)) (.s
  (1,0,-1) (.s (1,1,1) (.p (1,0,-1) (1,1,1) (1,-2,1)) (.s (2,-1,-1) (.s (1,0,2) (.p (2,-1,-1)
  (1,0,2) (2,5,-1)) (.s (2,0,-1) (.s (1,1,2) (.p (2,0,-1) (1,1,2) (1,-5,2)) (.t (1,-1,0)
  (1,1,-1) (1,1,2))) (.t (0,1,0) (1,0,2) (2,0,-1)))) (.t (0,1,-1) (1,1,1) (2,-1,-1)))) (.t
  (0,1,0) (1,0,-1) (1,0,1)))) (.t (0,1,-1) (1,-1,-1) (2,1,1)))) (.t (0,1,0) (1,0,-2) (2,0,1))))
  (.t (1,-1,-2) (1,-1,1) (1,1,0))))) (.t (0,1,-1) (0,1,1) (1,0,0)))))))) (.s (0,1,0) (.s
  (1,0,-1) (.p (0,1,0) (1,0,-1) (1,0,1)) (.s (1,0,0) (.p (0,1,0) (1,0,0) (0,0,1)) (.s (1,0,1)
  (.p (0,1,0) (1,0,1) (1,0,-1)) (.s (1,-1,0) (.s (1,1,-1) (.p (1,-1,0) (1,1,-1) (1,1,2)) (.s
  (1,1,1) (.p (1,-1,0) (1,1,1) (1,1,-2)) (.s (2,2,-1) (.p (1,-1,0) (2,2,-1) (1,1,4)) (.s
  (1,-2,-1) (.s (0,1,-2) (.p (1,-2,-1) (0,1,-2) (5,2,1)) (.s (0,2,1) (.s (2,-1,2) (.p (0,2,1)
  (2,-1,2) (5,2,-4)) (.s (1,-2,-2) (.s (0,1,-1) (.p (1,-2,-2) (0,1,-1) (4,1,1)) (.s (0,1,1) (.s
  (1,-1,1) (.p (0,1,1) (1,-1,1) (2,1,-1)) (.s (2,-1,-1) (.s (1,2,0) (.p (2,-1,-1) (1,2,0)
  (2,-1,5)) (.s (2,-1,0) (.s (1,2,1) (.p (2,-1,0) (1,2,1) (1,2,-5)) (.t (1,-1,1) (1,0,-1)
  (1,2,1))) (.t (0,0,1) (1,2,0) (2,-1,0)))) (.t (0,1,-1) (1,1,1) (2,-1,-1)))) (.t (0,1,-1)
  (0,1,1) (1,0,0)))) (.t (1,-2,-2) (2,-1,2) (2,2,-1)))) (.t (0,1,-2) (0,2,1) (1,0,0)))) (.t
  (1,-2,-1) (1,0,1) (1,1,-1)))))) (.s (1,1,0) (.s (1,-1,-1) (.p (1,1,0) (1,-1,-1) (1,-1,2)) (.s
  (1,-1,1) (.p (1,1,0) (1,-1,1) (1,-1,-2)) (.s (1,2,-1) (.s (0,1,2) (.p (1,2,-1) (0,1,2)
  (5,-2,1)) (.s (0,2,-1) (.s (1,1,2) (.p (0,2,-1) (1,1,2) (5,-1,-2)) (.s (1,1,-1) (.s (0,1,1)
  (.p (1,1,-1) (0,1,1) (2,-1,1)) (.s (0,1,-1) (.s (1,1,1) (.p (0,1,-1) (1,1,1) (2,-1,-1)) (.s
  (2,1,-1) (.s (1,-2,0) (.p (2,1,-1) (1,-2,0) (2,1,5)) (.s (2,1,0) (.s (1,-2,1) (.p (2,1,0)
  (1,-2,1) (1,-2,-5)) (.t (1,-2,1) (1,0,-1) (1,1,1))) (.t (0,0,1) (1,-2,0) (2,1,0)))) (.t
  (0,1,1) (1,-1,1) (2,1,-1)))) (.t (0,1,-1) (0,1,1) (1,0,0)))) (.t (1,-1,0) (1,1,-1) (1,1,2))))
  (.t (0,1,2) (0,2,-1) (1,0,0)))) (.t (1,-1,-1) (1,0,1) (1,2,-1))))) (.t (0,0,1) (1,-1,0)
  (1,1,0))))))) (.s (1,0,0) (.s (0,1,-1) (.p (1,0,0) (0,1,-1) (0,1,1)) (.s (0,1,1) (.p (1,0,0)
  (0,1,1) (0,1,-1)) (.s (1,-1,0) (.s (1,1,-1) (.p (1,-1,0) (1,1,-1) (1,1,2)) (.s (1,1,0) (.p
  (1,-1,0) (1,1,0) (0,0,1)) (.s (1,1,1) (.p (1,-1,0) (1,1,1) (1,1,-2)) (.s (2,2,-1) (.p (1,-1,0)
  (2,2,-1) (1,1,4)) (.s (2,-1,-1) (.s (1,0,2) (.p (2,-1,-1) (1,0,2) (2,5,-1)) (.s (2,0,-1) (.s
  (1,-1,2) (.p (2,0,-1) (1,-1,2) (1,5,2)) (.s (2,-1,1) (.s (1,0,-2) (.p (2,-1,1) (1,0,-2)
  (2,5,1)) (.s (2,0,1) (.s (1,-2,-2) (.p (2,0,1) (1,-2,-2) (2,5,-4)) (.s (2,-1,2) (.s (1,0,-1)
  (.p (2,-1,2) (1,0,-1) (1,4,1)) (.s (1,0,1) (.s (1,-1,-1) (.p (1,0,1) (1,-1,-1) (1,2,-1)) (.t
  (1,-1,-1) (1,-1,2) (1,1,0))) (.t (0,1,0) (1,0,-1) (1,0,1)))) (.t (1,-2,-2) (2,-1,2)
  (2,2,-1)))) (.t (0,1,0) (1,0,-2) (2,0,1)))) (.t (0,1,1) (1,1,-1) (2,-1,1)))) (.t (0,1,0)
  (1,0,2) (2,0,-1)))) (.t (0,1,-1) (1,1,1) (2,-1,-1))))))) (.s (1,1,0) (.s (1,-1,-1) (.p (1,1,0)
  (1,-1,-1) (1,-1,2)) (.s (1,-1,1) (.p (1,1,0) (1,-1,1) (1,-1,-2)) (.s (2,1,1) (.s (1,0,-2) (.p
  (2,1,1) (1,0,-2) (2,-5,1)) (.s (2,0,1) (.s (1,1,-2) (.p (2,0,1) (1,1,-2) (1,-5,-2)) (.s
  (2,1,-1) (.s (1,0,2) (.p (2,1,-1) (1,0,2) (2,-5,-1)) (.s (2,0,-1) (.s (1,1,2) (.p (2,0,-1)
  (1,1,2) (1,-5,2)) (.s (1,1,1) (.s (1,0,-1) (.p (1,1,1) (1,0,-1) (1,-2,1)) (.s (1,0,1) (.s
  (1,1,-1) (.p (1,0,1) (1,1,-1) (1,-2,-1)) (.t (1,-1,0) (1,1,-1) (1,1,2))) (.t (0,1,0) (1,0,-1)
  (1,0,1)))) (.t (1,-1,0) (1,1,-2) (1,1,1)))) (.t (0,1,0) (1,0,2) (2,0,-1)))) (.t (0,1,1)
  (1,-1,1) (2,1,-1)))) (.t (0,1,0) (1,0,-2) (2,0,1)))) (.t (0,1,-1) (1,-1,-1) (2,1,1))))) (.t
  (0,0,1) (1,-1,0) (1,1,0)))))) (.t (0,0,1) (0,1,0) (1,0,0)))))

theorem refutation_check : refutation.check [] = true := by decide +kernel

theorem good_spec {v : V3} (h : good v = true) :
    Primitive (vec v) ∧ ∃ a b c : ℕ, vec v ⬝ᵥ vec v = 2 ^ a * 3 ^ b * 5 ^ c := by
  simp only [good, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨h1, a, b, c, h2⟩ := h
  refine ⟨fun d hd => ?_, a, b, c, ?_⟩
  · have h3 : d ∣ (Int.gcd (Int.gcd v.1 v.2.1) v.2.2 : ℤ) :=
      Int.dvd_coe_gcd (Int.dvd_coe_gcd (hd 0) (hd 1)) (hd 2)
    rw [h1] at h3
    exact isUnit_of_dvd_one (by exact_mod_cast h3)
  · rw [← h2]; simp [vec, dot, dotProduct, Fin.sum_univ_three]

/-- **False variant.**  With the prime `5` added, the statement of T1 fails. -/
theorem S30_not_colorable : ¬ StatementFor S30 := by
  classical
  rintro ⟨c, hc⟩
  let q : V3 → Fin 3 → ℚ := fun v i => (vec v i : ℚ)
  have ne : ∀ v, good v = true → q v ≠ 0 := by
    intro v hv h0
    have hz : ∀ i, vec v i = 0 := fun i => by
      have := congrFun h0 i
      simpa [q] using this
    have := (good_spec hv).1 0 fun i => by rw [hz i]
    simp at this
  have mem : ∀ v (hv : good v = true), Projectivization.mk ℚ (q v) (ne v hv) ∈ S30 := fun v hv =>
    ⟨vec v, ne v hv, (good_spec hv).1, rfl, (good_spec hv).2⟩
  let b : V3 → Bool := fun v =>
    if h : good v = true then decide (c ⟨_, mem v h⟩ = 1) else false
  have orth : ∀ u v (hu : good u = true) (hv : good v = true), dot u v = 0 →
      Projectivization.orthogonal (Projectivization.mk ℚ (q u) (ne u hu))
        (Projectivization.mk ℚ (q v) (ne v hv)) := fun u v hu hv h => by
    rw [Projectivization.orthogonal_mk]
    have := congrArg (Int.cast : ℤ → ℚ) h
    simpa [dot, dotProduct, q, vec, Fin.sum_univ_three] using this
  have hb : ∀ u v w, goodTriple u v w = true →
      (b u).toNat + (b v).toNat + (b w).toNat = 1 := by
    intro u v w h
    simp only [goodTriple, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hu, hv⟩, hw⟩, h1⟩, h2⟩, h3⟩ := h
    have := hc ⟨_, mem u hu⟩ ⟨_, mem v hv⟩ ⟨_, mem w hw⟩ (orth u v hu hv h1) (orth u w hu hw h2)
      (orth v w hv hw h3)
    simp only [b, dif_pos hu, dif_pos hv, dif_pos hw]
    revert this
    generalize c ⟨_, mem u hu⟩ = x
    generalize c ⟨_, mem v hv⟩ = y
    generalize c ⟨_, mem w hw⟩ = t
    clear * -
    revert x y t
    decide
  have := Ref.sound b hb refutation [] (by simp)
  rw [refutation_check] at this
  exact Bool.noConfusion this

theorem StatementFor.mono {S S' : Set Dir} (h : S ⊆ S') (hS : StatementFor S') :
    StatementFor S := by
  obtain ⟨c, hc⟩ := hS
  exact ⟨fun p => c ⟨p.1, h p.2⟩, fun u v w => hc ⟨u.1, h u.2⟩ ⟨v.1, h v.2⟩ ⟨w.1, h w.2⟩⟩

/-- **False variant.**  The set of all rational directions is not colorable
(the Kochen–Specker theorem for `ℚ³`). -/
theorem all_directions_not_colorable : ¬ StatementFor Set.univ :=
  fun h => S30_not_colorable (h.mono (Set.subset_univ _))

/-- T1 is about a proper subset. -/
theorem S36_ne_S30 : S36 ≠ S30 := fun h =>
  S30_not_colorable (h ▸ (statementFor_S36.2 T1_full))

/-! ## 2. False variants of the height claim -/

/-- "All neighbors are higher" is false. -/
theorem not_all_higher : ¬ ∀ (g : Gam) (d : Fin 4), ht (g * RdG d) = ht g + 1 := by
  intro h
  have h1 := h 1 0
  have h2 := h (1 * RdG 0) 0
  rw [mul_assoc, RdG_sq, mul_one, h1] at h2
  omega

/-- "Every element has a lower neighbor" is false: it fails at height `0`. -/
theorem not_always_lower : ¬ ∀ g : Gam, ∃ d, ht (g * RdG d) < ht g := by
  intro h
  obtain ⟨d, hd⟩ := h 1
  have : ht (1 : Gam) = 0 := (ht_eq_zero_iff 1).2 Octa.one_mem
  omega

/-- "Two neighbors are lower" is false at every element. -/
theorem not_two_lower (g : Gam) : ¬ ∃ d d', d ≠ d' ∧ ht (g * RdG d) < ht g ∧
    ht (g * RdG d') < ht g := by
  rintro ⟨d, d', hne, h1, h2⟩
  obtain ⟨k, hk⟩ : ∃ k, ht g = k + 1 := ⟨ht g - 1, by omega⟩
  obtain ⟨d₀, -, h⟩ := height_claim g k hk
  have e1 : d = d₀ := by by_contra hc; have := h d hc; omega
  have e2 : d' = d₀ := by by_contra hc; have := h d' hc; omega
  exact hne (e1.trans e2.symm)

/-- The descent congruence needs a norm divisible by `9`; divisibility by `3` is not enough. -/
theorem descent_needs_nine : ¬ ∀ (r : Fin 3 → ℤ) (d : Fin 4) (j : Fin 3),
    (3 : ℤ) ∣ r 0 * r 0 + r 1 * r 1 + r 2 * r 2 → ¬ Div3 r → (3 : ℤ) ∣ dotD r d →
    (9 : ℤ) ∣ 2 * dotD r d * diagZ d j - 3 * r j := by
  intro h
  have h1 := h ![1, 1, 1] 0 0 (by decide) (fun hd => absurd (hd 0) (by decide)) (by decide)
  revert h1
  decide

/-! ## 3. False variants of the graph -/

/-- Without midpoints the construction fails: `z` fixes no coset of `O`
(Remark 3.7 of the manuscript). -/
theorem z_fixes_no_old (a : Gam ⧸ OG) : zG • a ≠ a := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  intro h
  have h1 : ((g⁻¹ * (zG * g) : Gam) : SO3) ∈ Octa := mkO_eq.1 h.symm
  have e1 : ((g⁻¹ * (zG * g) : Gam) : SO3) = (g : SO3)⁻¹ * z * (g : SO3)⁻¹⁻¹ := by
    rw [inv_inv, mul_assoc]; rfl
  have h2 : IsInvol ((g⁻¹ * (zG * g) : Gam) : SO3) := by
    rw [e1]; exact (rot_isInvol (diag_ne 0)).conj _
  obtain ⟨p, hp⟩ := tableO.surj _ h1 h2
  -- compare the axes
  have hz : (z : SO3).1 *ᵥ diag 0 = diag 0 := by
    have : rotM (diag 0) *ᵥ diag 0 = diag 0 := by decide +kernel
    exact this
  let x : Fin 3 → ℚ := (g : SO3).1ᵀ *ᵥ diag 0
  have hgx : (g : SO3).1 *ᵥ x = diag 0 := by
    simp only [x]
    rw [Matrix.mulVec_mulVec, SO3.mul_transpose, Matrix.one_mulVec]
  have hfix : rotM (axO p) *ᵥ x = x := by
    have e2 : rotM (axO p) = (g : SO3).1ᵀ * (z.1 * (g : SO3).1) := congrArg Subtype.val hp
    rw [e2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hgx, hz]
  have hnorm : x ⬝ᵥ x = 3 := by
    have e3 : x ⬝ᵥ x = diag 0 ⬝ᵥ diag 0 := by
      have : x ⬝ᵥ x = (g : SO3).1ᵀ *ᵥ diag 0 ⬝ᵥ x := rfl
      rw [this, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hgx]
    rw [e3]; decide +kernel
  -- `x` is a multiple of the axis, so `3 = t² |ax|²` with `|ax|² ∈ {1, 2}`
  have hax : ∀ p, axO p ⬝ᵥ axO p = 1 ∨ axO p ⬝ᵥ axO p = 2 := by decide +kernel
  have hmul : (axO p ⬝ᵥ x) ^ 2 = 3 * (axO p ⬝ᵥ axO p) := by
    have h0 := dot_self_ne_zero (axO_ne p)
    have h3 : (2 / (axO p ⬝ᵥ axO p) * (axO p ⬝ᵥ x)) • axO p = (2 : ℚ) • x := by
      have h4 := hfix
      rw [rotM, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Matrix.vecMulVec_mulVec] at h4
      have h5 := sub_eq_iff_eq_add.1 h4
      rw [two_smul, ← h5]
      ext i
      simp [mul_comm, mul_left_comm, mul_assoc]
    have h6 := congrArg (fun y => y ⬝ᵥ x) h3
    simp only [smul_dotProduct, hnorm, smul_eq_mul] at h6
    field_simp at h6
    linear_combination h6
  rcases hax p with h | h <;> rw [h] at hmul
  · have : IsSquare (3 : ℚ) := ⟨axO p ⬝ᵥ x, by rw [← pow_two, hmul]; norm_num⟩
    exact absurd this (by decide +kernel)
  · have : IsSquare (6 : ℚ) := ⟨axO p ⬝ᵥ x, by rw [← pow_two, hmul]; norm_num⟩
    exact absurd this (by decide +kernel)

/-- A wrong graph: cosets of `K` instead of cosets of `D` as midpoints. -/
def wrongGraph : SimpleGraph ((Gam ⧸ OG) ⊕ (Gam ⧸ K.subgroupOf Gam)) where
  Adj x y := match x, y with
    | .inl a, .inr b => ∃ g : Gam, a = (g : Gam ⧸ OG) ∧ b = (g : Gam ⧸ K.subgroupOf Gam)
    | .inr b, .inl a => ∃ g : Gam, a = (g : Gam ⧸ OG) ∧ b = (g : Gam ⧸ K.subgroupOf Gam)
    | _, _ => False
  symm := ⟨by rintro (a | a) (b | b) h <;> exact h⟩
  loopless := ⟨by rintro (a | a) h <;> exact h⟩

/-- The wrong graph is not connected, so it is not a tree. -/
theorem wrongGraph_not_isTree : ¬ wrongGraph.IsTree := by
  intro hT
  let φ : (Gam ⧸ OG) ⊕ (Gam ⧸ K.subgroupOf Gam) → Gam ⧸ OG := fun x => match x with
    | .inl a => a
    | .inr b => Quotient.liftOn' b (fun g => (g : Gam ⧸ OG)) (by
        intro g h hgh
        rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hgh
        exact mkO_eq.2 hgh.1)
  have hφ : ∀ x y, wrongGraph.Adj x y → φ x = φ y := by
    rintro (a | a) (b | b) h
    · exact absurd h id
    · obtain ⟨g, rfl, rfl⟩ := h; rfl
    · obtain ⟨g, rfl, rfl⟩ := h; rfl
    · exact absurd h id
  have hw : ∀ {x y} (_ : wrongGraph.Walk x y), φ x = φ y := by
    intro x y p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hφ _ _ h).trans ih
  obtain ⟨p⟩ := hT.connected.preconnected (.inl ((1 : Gam) : Gam ⧸ OG)) (.inl (zG : Gam ⧸ OG))
  have h1 := mkO_eq.1 (hw p)
  rw [inv_one, one_mul] at h1
  exact z_not_mem_Octa h1

end KSProbe.Checks2

#print axioms KSProbe.Checks2.S30_not_colorable
#print axioms KSProbe.Checks2.all_directions_not_colorable
#print axioms KSProbe.Checks2.S36_ne_S30
#print axioms KSProbe.Checks2.not_all_higher
#print axioms KSProbe.Checks2.not_always_lower
#print axioms KSProbe.Checks2.not_two_lower
#print axioms KSProbe.Checks2.descent_needs_nine
#print axioms KSProbe.Checks2.z_fixes_no_old
#print axioms KSProbe.Checks2.wrongGraph_not_isTree

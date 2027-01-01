module
public import Solution
@[expose] public section

/-!
The transport relations must be valid even after enabling the final output
of any interval. Adapted from HomotopyTypes/Blocks/Realization.lean.
The support used here is the union of the possible supports. This makes
the transport faces independent of the subset of exchanged summands.
-/
open Finset
namespace HomotopyTypes.Blocks.Setup
variable {V : Type} [LinearOrder V] [Fintype V] [OrderBot V] {s k N : ℕ} {A : Type} [LinearOrder A]
  {ι : Type} {D : Setup V s k N A ι}
section Defs
variable (D : Setup V s k N A ι)
/-- The live pairs at a digit. -/
def wideAt (i : ι) (t : ℕ) (x y : Aux) : Prop :=
  t < D.ℓ i ∧ Live (D.c i t) (D.d i t) (D.θ i t) False x y

/-- The generators. -/
def wide : Set (Finset V) :=
  {q | ∃ i t x y, D.wideAt i t x y ∧ q = D.F.face (D.S i t) {D.b i t x, D.b i t y}}

end Defs

section Solutions
variable {H : Type} [AddCommGroup H] {g : Finset V → H}

omit [Fintype V] in
theorem wide_vanish (hg : ∀ q, q ∉ D.wide → g q = 0) (M : Finset (Fin s)) (w : Finset A)
    (hw : w.card ≠ 2) : g (D.F.face M w) = 0 := by
  apply hg
  rintro ⟨i, t, x, y, h, e⟩
  exact hw (by rw [(D.F.face_inj e).2, card_pair (b_ne h.2.ne)])

omit [Fintype V] in
theorem wide_dead (hg : ∀ q, q ∉ D.wide → g q = 0) {i : ι} {t : ℕ} (ht : t < D.ℓ i) {x y : Aux}
    (h1 : ¬ D.wideAt i t x y) (h2 : ¬ D.wideAt i t y x) :
    D.F.pair g (D.S i t) (D.b i t x) (D.b i t y) = 0 := by
  have : g (D.F.face (D.S i t) {D.b i t x, D.b i t y}) = 0 := by
    apply hg
    rintro ⟨i', t', x', y', h, e⟩
    obtain ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := decode_pair ht h.1 h.2.ne e
    · exact h1 h
    · exact h2 h
  unfold Frame.pair
  rw [this]; simp

end Solutions
omit [Fintype V] in
/-- Between two consecutive digits there are faces whose relations compare the values at the two
digits. -/
theorem wide_step (D : Setup V s k N A ι) (i : ι) (t : ℕ) (ht : t + 1 < D.ℓ i) :
    ∃ phase : ℤ, phase * phase = 1 ∧ ∀ x, (x = Aux.a ∨ x = Aux.b) → ∃ f : Finset V, f.card = k + 3 ∧ ⊥ ∉ f ∧
      ∀ (H : Type) [AddCommGroup H] (g : Finset V → H), (∀ q, q ∉ D.wide → g q = 0) →
        (facetSum g f = 0 ↔
          g (D.F.face (D.S i (t + 1)) {D.b i (t + 1) x, D.b i (t + 1) (.col (D.d i t))}) =
            phase • g (D.F.face (D.S i t) {D.b i t x, D.b i t (.col (D.d i t))})) := by
  have hu := pos_succ_lt ht
  have hSu : D.S i (t + 1) = D.L.S (D.pos i t + 1) := by unfold S; rw [D.pos_succ]
  have hbu : D.b i (t + 1) = D.L.b (D.pos i t + 1) := by unfold b; rw [D.pos_succ]
  rcases D.L.step _ hu with ⟨hb, U, x₀, y₀, h1, h2, h3, h4, hS, h5⟩ | ⟨hS, hb, hne⟩
  · -- the set moves
    have hb' : D.b i (t + 1) = D.b i t := by rw [hbu, hb]; rfl
    have hxy : x₀ ≠ y₀ := by rintro rfl; exact hS (h3.symm.trans h4)
    have s1 := incidence_sq x₀ (U.erase x₀)
    have s2 := incidence_sq y₀ (U.erase y₀)
    have hUc : U.card = k + 1 := by
      have := card_erase_add_one h1
      rw [h3, D.L.card_eq _ (by omega)] at this
      exact this.symm
    refine ⟨-(incidence x₀ (U.erase x₀) * incidence y₀ (U.erase y₀)), ?_, ?_⟩
    · linear_combination (incidence y₀ (U.erase y₀)) ^ 2 * s1 + s2
    intro x hx
    have hxd : D.b i t x ≠ D.b i t (.col (D.d i t)) := b_ne (ab_lt hx _).ne
    refine ⟨D.F.face U {D.b i t x, D.b i t (.col (D.d i t))}, ?_, D.F.bot_notMem _ _, ?_⟩
    · rw [D.F.face_card, hUc, card_pair hxd]
    intro H _ g hg
    rw [hb', D.F.facetSum_edge g (card_pair hxd)
      (fun M' w' hw' => wide_vanish hg M' w' (by omega)) hxy h1 h2]
    · have e1 : D.S i t = U.erase x₀ := h3.symm
      have e2 : D.S i (t + 1) = U.erase y₀ := hSu.trans h4.symm
      rw [e1, e2]
      generalize incidence x₀ _ = a at *
      generalize incidence y₀ _ = b at *
      constructor
      · intro h
        have h' := congrArg (fun z => b • z) h
        simp only [smul_add, smul_smul, s2, one_smul, smul_zero] at h'
        rw [add_comm, add_eq_zero_iff_eq_neg] at h'
        rw [h', ← neg_smul]; congr 1; ring
      · intro h
        rw [h, smul_smul, ← add_smul]
        have : a + b * -(a * b) = 0 := by linear_combination (-a) * s2
        rw [this, zero_smul]
    · intro w hw n1 n2
      apply hg
      rintro ⟨i', t', x', y', h, e⟩
      obtain ⟨e1, e2⟩ := D.F.face_inj e
      have hcase : D.b i' t' x' = D.b i t x ∧ D.b i' t' y' = D.b i t (.col (D.d i t)) := by
        rcases pair_cases hxd e2.symm with h' | ⟨a1, a2⟩
        · exact h'
        · exfalso
          have c1 : x' = .col (D.d i t) := by rw [← D.col_b i' t' x', a1, D.col_b]
          subst c1
          exact absurd h.2 (by simp [Live])
      obtain ⟨a1, a2⟩ := hcase
      have c1 : x' = x := by rw [← D.col_b i' t' x', a1, D.col_b]
      have c2 : y' = .col (D.d i t) := by rw [← D.col_b i' t' y', a2, D.col_b]
      subst c1 c2
      have hcd : D.d i t = D.c i' t' ∨ D.d i t = D.d i' t' := by
        have := h.2
        rcases hx with rfl | rfl <;> simp only [Live] at this <;> tauto
      have := h5 w hw _ (D.pos_lt i' t' h.1) e1 x' hx a1 a2 (by
        rcases hcd with e | e
        · exact Or.inl e.symm
        · exact Or.inr e.symm)
      have er : ∀ a ∈ U, U.erase w = U.erase a → w = a := by
        intro a ha e
        by_contra hne'
        have : a ∈ U.erase w := mem_erase.mpr ⟨Ne.symm hne', ha⟩
        rw [e] at this
        exact (mem_erase.mp this).1 rfl
      rcases this with e' | e'
      · exact n1 (er _ h1 (by rw [e1, h3]; unfold S; rw [e']))
      · exact n2 (er _ h2 (by rw [e1, h4]; unfold S; rw [e']))
  · -- the block changes
    refine ⟨1, by norm_num, fun x hx => ?_⟩
    have hS' : D.S i (t + 1) = D.S i t := hSu.trans hS
    have hb' : D.b i (t + 1) (.col (D.d i t)) = D.b i t (.col (D.d i t)) := by rw [hbu]; exact hb
    have hn : D.b i t x ≠ D.b i (t + 1) x := by rw [hbu]; exact (hne x hx).symm
    have n1 : D.b i t x < D.b i t (.col (D.d i t)) := b_lt.mpr (ab_lt hx _)
    have n2 : D.b i (t + 1) x < D.b i t (.col (D.d i t)) := by
      rw [← hb']; exact b_lt.mpr (ab_lt hx _)
    refine ⟨D.F.face (D.S i t) {D.b i t x, D.b i (t + 1) x, D.b i t (.col (D.d i t))}, ?_,
      D.F.bot_notMem _ _, ?_⟩
    · rw [D.F.face_card, S_card (by omega), card_eq_three.mpr ⟨_, _, _, hn, n1.ne, n2.ne, rfl⟩]
    intro H _ g hg
    have h0 : D.F.pair g (D.S i t) (D.b i t x) (D.b i (t + 1) x) = 0 := by
      have : g (D.F.face (D.S i t) {D.b i t x, D.b i (t + 1) x}) = 0 := by
        apply hg
        rintro ⟨i', t', x', y', h, e⟩
        obtain ⟨-, e2⟩ := D.F.face_inj e
        have hc : x' = x ∧ y' = x := by
          rcases pair_cases hn e2.symm with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
          exact ⟨by rw [← D.col_b i' t' x', a1, D.col_b], by rw [← D.col_b i' t' y', a2, D.col_b]⟩
        exact h.2.ne (hc.1.trans hc.2.symm)
      unfold Frame.pair; rw [this]; simp
    rw [D.F.facetSum_tri g (fun M w hw => wide_vanish hg M w (by omega)) hn n2.ne n1.ne, h0, zero_add,
      hS', hb', one_smul,
      D.F.pair_symm g (fun y => wide_vanish hg _ _ (by simp)) (D.b i t x), add_neg_eq_zero]
    unfold Frame.pair
    rw [ite_eq_left n1, ite_eq_left n2]

open Classical in
/-- The sign between two consecutive digits. -/
noncomputable def phase (D : Setup V s k N A ι) (i : ι) (t : ℕ) : ℤ :=
  if h : t + 1 < D.ℓ i then (D.wide_step i t h).choose else 1

open Classical in
/-- The face that transports the value at the column `x` between two consecutive digits. -/
noncomputable def transit (D : Setup V s k N A ι) (i : ι) (t : ℕ) (x : Aux) : Finset V :=
  if h : t + 1 < D.ℓ i ∧ (x = Aux.a ∨ x = Aux.b) then
    ((D.wide_step i t h.1).choose_spec.2 x h.2).choose else ∅

/-- The extra faces. -/
def relations (D : Setup V s k N A ι) : Set (Finset V) :=
  {f | (∃ i t x y z, t < D.ℓ i ∧ Tri (D.c i t) (D.d i t) (D.θ i t) (t = 0) x y z ∧
      f = D.F.face (D.S i t) {D.b i t x, D.b i t y, D.b i t z}) ∨
    ∃ i t x, t + 1 < D.ℓ i ∧ (x = Aux.a ∨ x = Aux.b) ∧ f = D.transit i t x}

/-- The accumulated sign. -/
noncomputable def signAt (D : Setup V s k N A ι) (i : ι) : ℕ → ℤ
  | 0 => 1
  | t + 1 => D.phase i t * signAt D i t

omit [Fintype V] in
theorem phase_sq (i : ι) (t : ℕ) : D.phase i t * D.phase i t = 1 := by
  unfold phase
  split_ifs with h
  · exact (D.wide_step i t h).choose_spec.1
  · rfl

omit [Fintype V] in
theorem signAt_sq (i : ι) (t : ℕ) : D.signAt i t * D.signAt i t = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change D.phase _ _ * D.signAt i t * (D.phase _ _ * D.signAt i t) = 1
    have := D.phase_sq i t
    linear_combination (D.signAt i t) ^ 2 * this + ih

omit [Fintype V] in
theorem transit_spec {i : ι} {t : ℕ} {x : Aux} (ht : t + 1 < D.ℓ i) (hx : x = Aux.a ∨ x = Aux.b) :
    (D.transit i t x).card = k + 3 ∧ ⊥ ∉ D.transit i t x ∧
      ∀ (H : Type) [AddCommGroup H] (g : Finset V → H), (∀ q, q ∉ D.wide → g q = 0) →
        (facetSum g (D.transit i t x) = 0 ↔
          g (D.F.face (D.S i (t + 1)) {D.b i (t + 1) x, D.b i (t + 1) (.col (D.d i t))}) =
            D.phase i t • g (D.F.face (D.S i t) {D.b i t x, D.b i t (.col (D.d i t))})) := by
  unfold transit phase
  rw [dite_eq_left ⟨ht, hx⟩, dite_eq_left ht]
  exact ((D.wide_step i t ht).choose_spec.2 x hx).choose_spec

omit [Fintype V] in
theorem relations_spec : IsExtra (k + 2) D.relations := by
  rintro f (⟨i, t, x, y, z, ht, h, rfl⟩ | ⟨i, t, x, ht, hx, rfl⟩)
  · refine ⟨?_, D.F.bot_notMem _ _⟩
    obtain ⟨h1, h2, h3⟩ := h.ne (c_ne_d ht)
    rw [D.F.face_card, S_card ht, card_eq_three.mpr ⟨_, _, _, b_ne h1, b_ne h3, b_ne h2, rfl⟩]
  · exact ⟨(transit_spec ht hx).1, (transit_spec ht hx).2.1⟩


end HomotopyTypes.Blocks.Setup

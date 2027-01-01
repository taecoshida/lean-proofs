module

public import HomotopyTypes.Blocks.Faces
public import HomotopyTypes.Layout

@[expose] public section

/-!
# The realization theorem along a track

A track is a sequence of positions. At each position there is a set of main vertices and a block of
twelve auxiliary vertices, one in each column. Between consecutive positions either the set moves
and the block stays, or the block changes and the set stays. In the second case the two blocks share
the vertex in the column of the outgoing color.
-/

open Finset

namespace HomotopyTypes.Blocks

/-- The combinatorial input of the construction. The position `τ` has the incoming color `c τ` and
the outgoing color `c (τ + 1)`. -/
structure Track (s k N : ℕ) (A : Type) [LinearOrder A] where
  /-- The sets. -/
  S : ℕ → Finset (Fin s)
  /-- The blocks. -/
  b : ℕ → Aux → A
  /-- The colors. -/
  c : ℕ → Color
  /-- The column of an auxiliary vertex. -/
  col : A → Aux
  col_b : ∀ τ x, col (b τ x) = x
  col_lt : ∀ u v, col u < col v → u < v
  card_eq : ∀ τ < N, (S τ).card = k
  inj : ∀ τ < N, ∀ τ' < N, ∀ x y, x ≠ y → S τ = S τ' → b τ x = b τ' x → b τ y = b τ' y → τ = τ'
  c_ne : ∀ τ < N, c τ ≠ c (τ + 1)
  step : ∀ τ, τ + 1 < N →
    (b (τ + 1) = b τ ∧ ∃ (V : Finset (Fin s)) (x y : Fin s), x ∈ V ∧ y ∈ V ∧
      V.erase x = S τ ∧ V.erase y = S (τ + 1) ∧ S τ ≠ S (τ + 1) ∧
      ∀ w ∈ V, ∀ v < N, V.erase w = S v → ∀ x, (x = Aux.a ∨ x = Aux.b) →
        b v x = b τ x → b v (.col (c (τ + 1))) = b τ (.col (c (τ + 1))) →
        c v = c (τ + 1) ∨ c (v + 1) = c (τ + 1) → v = τ ∨ v = τ + 1) ∨
    (S (τ + 1) = S τ ∧ b (τ + 1) (.col (c (τ + 1))) = b τ (.col (c (τ + 1))) ∧
      ∀ x, (x = Aux.a ∨ x = Aux.b) → b (τ + 1) x ≠ b τ x)

/-- All data of the construction. The `i`-th order is `X i (ℓ i)`, and its digits occupy the
positions `pos i t` with `t < ℓ i`. -/
structure Setup (V : Type) [LinearOrder V] [OrderBot V] (s k N : ℕ) (A : Type) [LinearOrder A]
    (ι : Type) where
  /-- The vertices. -/
  F : Frame V s A
  /-- The track. -/
  L : Track s k N A
  /-- The numbers of digits. -/
  ℓ : ι → ℕ
  /-- The positions. -/
  pos : ι → ℕ → ℕ
  /-- The partial values. -/
  X : ι → ℕ → ℤ
  /-- The orders. -/
  m : ι → ℕ
  m_pos : ∀ i, 0 < m i
  ℓ_pos : ∀ i, 0 < ℓ i
  pos_lt : ∀ i t, t < ℓ i → pos i t < N
  pos_succ : ∀ i t, pos i (t + 1) = pos i t + 1
  pos_inj : ∀ i t i' t', t < ℓ i → t' < ℓ i' → pos i t = pos i' t' → i = i' ∧ t = t'
  X_zero : ∀ i, X i 0 = 1
  X_last : ∀ i, X i (ℓ i) = m i
  digit : ∀ i t, t < ℓ i → 2 * X i t - X i (t + 1) = 0 ∨ 2 * X i t - X i (t + 1) = 1

variable {V : Type} [LinearOrder V] [Fintype V] [OrderBot V] {s k N : ℕ} {A : Type} [LinearOrder A]
  {ι : Type}

namespace Setup

section Defs
variable (D : Setup V s k N A ι)

/-- The set at a digit. -/
def S (i : ι) (t : ℕ) : Finset (Fin s) := D.L.S (D.pos i t)
/-- The block at a digit. -/
def b (i : ι) (t : ℕ) : Aux → A := D.L.b (D.pos i t)
/-- The incoming color. -/
def c (i : ι) (t : ℕ) : Color := D.L.c (D.pos i t)
/-- The outgoing color. -/
def d (i : ι) (t : ℕ) : Color := D.L.c (D.pos i t + 1)
/-- The digit. -/
def θ (i : ι) (t : ℕ) : ℤ := 2 * D.X i t - D.X i (t + 1)

/-- The live pairs at a digit. -/
def LiveAt (i : ι) (t : ℕ) (x y : Aux) : Prop :=
  t < D.ℓ i ∧ Live (D.c i t) (D.d i t) (D.θ i t) (t + 1 = D.ℓ i) x y

/-- The generators. -/
def R : Set (Finset V) :=
  {q | ∃ i t x y, D.LiveAt i t x y ∧ q = D.F.face (D.S i t) {D.b i t x, D.b i t y}}

end Defs

variable {D : Setup V s k N A ι}

omit [Fintype V] in
theorem col_b (i : ι) (t : ℕ) (x : Aux) : D.L.col (D.b i t x) = x := D.L.col_b _ x

omit [Fintype V] in
theorem b_inj {i : ι} {t : ℕ} {x y : Aux} (h : D.b i t x = D.b i t y) : x = y := by
  rw [← D.col_b i t x, h, D.col_b]

omit [Fintype V] in
theorem b_ne {i : ι} {t : ℕ} {x y : Aux} (h : x ≠ y) : D.b i t x ≠ D.b i t y :=
  fun e => h (b_inj e)

omit [Fintype V] in
theorem b_lt {i : ι} {t : ℕ} {x y : Aux} : D.b i t x < D.b i t y ↔ x < y := by
  constructor
  · intro h
    rcases lt_trichotomy x y with h' | rfl | h'
    · exact h'
    · exact absurd h (lt_irrefl _)
    · exact absurd (D.L.col_lt _ _ (by rw [col_b, col_b]; exact h')) h.not_gt
  · intro h; exact D.L.col_lt _ _ (by rw [col_b, col_b]; exact h)

omit [Fintype V] in
theorem c_ne_d {i : ι} {t : ℕ} (ht : t < D.ℓ i) : D.c i t ≠ D.d i t :=
  D.L.c_ne _ (D.pos_lt i t ht)

omit [Fintype V] in
theorem c_succ (i : ι) (t : ℕ) : D.c i (t + 1) = D.d i t := by
  unfold c d; rw [D.pos_succ]

omit [Fintype V] in
theorem S_card {i : ι} {t : ℕ} (ht : t < D.ℓ i) : (D.S i t).card = k :=
  D.L.card_eq _ (D.pos_lt i t ht)

omit [Fintype V] in
theorem pos_succ_lt {i : ι} {t : ℕ} (ht : t + 1 < D.ℓ i) : D.pos i t + 1 < N := by
  rw [← D.pos_succ]; exact D.pos_lt i _ ht

/-- Two pairs with the same members agree up to order. -/
theorem pair_cases {B : Type} [DecidableEq B] {x y x' y' : B} (hne : x' ≠ y')
    (e : ({x, y} : Finset B) = {x', y'}) : (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  have m1 : x' ∈ ({x, y} : Finset B) := e ▸ mem_insert_self _ _
  have m2 : y' ∈ ({x, y} : Finset B) := e ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at m1 m2
  rcases m1 with h1 | h1 <;> rcases m2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩
  · exact absurd (h1.trans h2.symm) hne

omit [Fintype V] in
/-- A pair at a position determines the position and the columns. -/
theorem decode_pair {i i' : ι} {t t' : ℕ} (ht : t < D.ℓ i) (ht' : t' < D.ℓ i') {x y x' y' : Aux}
    (hne : x' ≠ y')
    (e : D.F.face (D.S i t) {D.b i t x, D.b i t y} =
      D.F.face (D.S i' t') {D.b i' t' x', D.b i' t' y'}) :
    i = i' ∧ t = t' ∧ ((x = x' ∧ y = y') ∨ (x = y' ∧ y = x')) := by
  obtain ⟨e1, e2⟩ := D.F.face_inj e
  have key : ∀ {x y : Aux}, x = x' → y = y' → D.b i t x = D.b i' t' x' →
      D.b i t y = D.b i' t' y' → i = i' ∧ t = t' := by
    rintro x y rfl rfl h1 h2
    exact D.pos_inj i t i' t' ht ht'
      (D.L.inj _ (D.pos_lt i t ht) _ (D.pos_lt i' t' ht') x y hne e1 h1 h2)
  rcases pair_cases (b_ne hne) e2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have c1 : x = x' := by rw [← D.col_b i t x, h1, D.col_b]
    have c2 : y = y' := by rw [← D.col_b i t y, h2, D.col_b]
    obtain ⟨a, b⟩ := key c1 c2 h1 h2
    exact ⟨a, b, Or.inl ⟨c1, c2⟩⟩
  · have c1 : x = y' := by rw [← D.col_b i t x, h1, D.col_b]
    have c2 : y = x' := by rw [← D.col_b i t y, h2, D.col_b]
    obtain ⟨a, b⟩ := key c2 c1 h2 h1
    exact ⟨a, b, Or.inr ⟨c1, c2⟩⟩

omit [Fintype V] in
/-- A generator determines its position and its pair. -/
theorem decode {i i' : ι} {t t' : ℕ} {x y x' y' : Aux} (h : D.LiveAt i t x y)
    (h' : D.LiveAt i' t' x' y')
    (e : D.F.face (D.S i t) {D.b i t x, D.b i t y} =
      D.F.face (D.S i' t') {D.b i' t' x', D.b i' t' y'}) :
    i = i' ∧ t = t' ∧ x = x' ∧ y = y' := by
  obtain ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := decode_pair h.1 h'.1 h'.2.ne e
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact absurd h'.2 h.2.asymm

omit [Fintype V] in
theorem R_spec {q : Finset V} (h : q ∈ D.R) : ⊥ ∉ q ∧ q.card = k + 2 := by
  obtain ⟨i, t, x, y, h, rfl⟩ := h
  refine ⟨D.F.bot_notMem _ _, ?_⟩
  rw [D.F.face_card, S_card h.1, card_pair (b_ne h.2.ne)]

section Solutions
variable {H : Type} [AddCommGroup H] {g : Finset V → H}

omit [Fintype V] in
theorem vanish (hg : ∀ q, q ∉ D.R → g q = 0) (M : Finset (Fin s)) (w : Finset A)
    (hw : w.card ≠ 2) : g (D.F.face M w) = 0 := by
  apply hg
  rintro ⟨i, t, x, y, h, e⟩
  exact hw (by rw [(D.F.face_inj e).2, card_pair (b_ne h.2.ne)])

omit [Fintype V] in
theorem dead (hg : ∀ q, q ∉ D.R → g q = 0) {i : ι} {t : ℕ} (ht : t < D.ℓ i) {x y : Aux}
    (h1 : ¬ D.LiveAt i t x y) (h2 : ¬ D.LiveAt i t y x) :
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

theorem ab_lt {x : Aux} (hx : x = Aux.a ∨ x = Aux.b) (d : Color) : x < .col d := by
  have h2 : ∀ d : Color, Aux.a < .col d ∧ Aux.b < .col d := by decide
  rcases hx with rfl | rfl
  · exact (h2 _).1
  · exact (h2 _).2

omit [Fintype V] in
/-- Between two consecutive digits there are faces whose relations compare the values at the two
digits. -/
theorem step_exists (D : Setup V s k N A ι) (i : ι) (t : ℕ) (ht : t + 1 < D.ℓ i) :
    ∃ η : ℤ, η * η = 1 ∧ ∀ x, (x = Aux.a ∨ x = Aux.b) → ∃ f : Finset V, f.card = k + 3 ∧ ⊥ ∉ f ∧
      ∀ (H : Type) [AddCommGroup H] (g : Finset V → H), (∀ q, q ∉ D.R → g q = 0) →
        (facetSum g f = 0 ↔
          g (D.F.face (D.S i (t + 1)) {D.b i (t + 1) x, D.b i (t + 1) (.col (D.d i t))}) =
            η • g (D.F.face (D.S i t) {D.b i t x, D.b i t (.col (D.d i t))})) := by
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
      (fun M' w' hw' => vanish hg M' w' (by omega)) hxy h1 h2]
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
    rw [D.F.facetSum_tri g (fun M w hw => vanish hg M w (by omega)) hn n2.ne n1.ne, h0, zero_add,
      hS', hb', one_smul,
      D.F.pair_symm g (fun y => vanish hg _ _ (by simp)) (D.b i t x), add_neg_eq_zero]
    unfold Frame.pair
    rw [ite_eq_left n1, ite_eq_left n2]

open Classical in
/-- The sign between two consecutive digits. -/
noncomputable def η (D : Setup V s k N A ι) (i : ι) (t : ℕ) : ℤ :=
  if h : t + 1 < D.ℓ i then (D.step_exists i t h).choose else 1

open Classical in
/-- The face that transports the value at the column `x` between two consecutive digits. -/
noncomputable def link (D : Setup V s k N A ι) (i : ι) (t : ℕ) (x : Aux) : Finset V :=
  if h : t + 1 < D.ℓ i ∧ (x = Aux.a ∨ x = Aux.b) then
    ((D.step_exists i t h.1).choose_spec.2 x h.2).choose else ∅

/-- The extra faces. -/
def E (D : Setup V s k N A ι) : Set (Finset V) :=
  {f | (∃ i t x y z, t < D.ℓ i ∧ Tri (D.c i t) (D.d i t) (D.θ i t) (t = 0) x y z ∧
      f = D.F.face (D.S i t) {D.b i t x, D.b i t y, D.b i t z}) ∨
    ∃ i t x, t + 1 < D.ℓ i ∧ (x = Aux.a ∨ x = Aux.b) ∧ f = D.link i t x}

/-- The accumulated sign. -/
noncomputable def ε (D : Setup V s k N A ι) (i : ι) : ℕ → ℤ
  | 0 => 1
  | t + 1 => D.η i t * ε D i t

omit [Fintype V] in
theorem η_sq (i : ι) (t : ℕ) : D.η i t * D.η i t = 1 := by
  unfold η
  split_ifs with h
  · exact (D.step_exists i t h).choose_spec.1
  · rfl

omit [Fintype V] in
theorem ε_sq (i : ι) (t : ℕ) : D.ε i t * D.ε i t = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change D.η _ _ * D.ε i t * (D.η _ _ * D.ε i t) = 1
    have := D.η_sq i t
    linear_combination (D.ε i t) ^ 2 * this + ih

omit [Fintype V] in
theorem link_spec {i : ι} {t : ℕ} {x : Aux} (ht : t + 1 < D.ℓ i) (hx : x = Aux.a ∨ x = Aux.b) :
    (D.link i t x).card = k + 3 ∧ ⊥ ∉ D.link i t x ∧
      ∀ (H : Type) [AddCommGroup H] (g : Finset V → H), (∀ q, q ∉ D.R → g q = 0) →
        (facetSum g (D.link i t x) = 0 ↔
          g (D.F.face (D.S i (t + 1)) {D.b i (t + 1) x, D.b i (t + 1) (.col (D.d i t))}) =
            D.η i t • g (D.F.face (D.S i t) {D.b i t x, D.b i t (.col (D.d i t))})) := by
  unfold link η
  rw [dite_eq_left ⟨ht, hx⟩, dite_eq_left ht]
  exact ((D.step_exists i t ht).choose_spec.2 x hx).choose_spec

omit [Fintype V] in
theorem isExtra : IsExtra (k + 2) D.E := by
  rintro f (⟨i, t, x, y, z, ht, h, rfl⟩ | ⟨i, t, x, ht, hx, rfl⟩)
  · refine ⟨?_, D.F.bot_notMem _ _⟩
    obtain ⟨h1, h2, h3⟩ := h.ne (c_ne_d ht)
    rw [D.F.face_card, S_card ht, card_eq_three.mpr ⟨_, _, _, b_ne h1, b_ne h3, b_ne h2, rfl⟩]
  · exact ⟨(link_spec ht hx).1, (link_spec ht hx).2.1⟩

section Solutions
variable {H : Type} [AddCommGroup H] {g : Finset V → H}

omit [Fintype V] in
/-- Every solution of the relations is determined by one value for each order. -/
theorem solve (hg : Satisfies D.R D.E g) (i : ι) :
    ∃ ζ : H, D.m i • ζ = 0 ∧ ∀ t x y, D.LiveAt i t x y → D.F.pair g (D.S i t) (D.b i t x) (D.b i t y) =
      (D.ε i t * coef (D.c i t) (D.d i t) (D.θ i t) (D.X i t) x y) • ζ := by
  have h1 : ∀ M x, g (D.F.face M {x}) = 0 := fun M x => vanish hg.1 M _ (by simp)
  have htri : ∀ t < D.ℓ i, ∀ x y z, Tri (D.c i t) (D.d i t) (D.θ i t) (t = 0) x y z →
      D.F.pair g (D.S i t) (D.b i t x) (D.b i t y) + D.F.pair g (D.S i t) (D.b i t y) (D.b i t z) + D.F.pair g (D.S i t) (D.b i t z) (D.b i t x) = 0 := by
    intro t ht x y z h
    obtain ⟨n1, n2, n3⟩ := h.ne (c_ne_d ht)
    rw [← D.F.facetSum_tri g (fun M w hw => vanish hg.1 M w (by omega)) (b_ne n1) (b_ne n2) (b_ne n3)]
    exact hg.2 _ (Or.inl ⟨i, t, x, y, z, ht, h, rfl⟩)
  have hdead : ∀ t < D.ℓ i, ∀ x y,
      ¬ Live (D.c i t) (D.d i t) (D.θ i t) (t + 1 = D.ℓ i) x y →
      ¬ Live (D.c i t) (D.d i t) (D.θ i t) (t + 1 = D.ℓ i) y x →
      D.F.pair g (D.S i t) (D.b i t x) (D.b i t y) = 0 :=
    fun t ht x y a b => dead hg.1 ht (fun h => a h.2) (fun h => b h.2)
  let ζ := D.F.pair g (D.S i 0) (D.b i 0 .a) (D.b i 0 (.col (D.c i 0)))
  have loc := fun t (ht : t < D.ℓ i) => solve_local (H := H) (e := D.ε i t) (X := D.X i t)
    (D.digit i t ht) (c_ne_d ht) (fun x y => D.F.pair g (D.S i t) (D.b i t x) (D.b i t y)) (fun x y => D.F.pair_symm g (h1 _) _ _)
    (hdead t ht) (htri t ht) (ζ := ζ)
  have main : ∀ t < D.ℓ i, D.F.pair g (D.S i t) (D.b i t .a) (D.b i t (.col (D.c i t))) = D.ε i t • ζ ∧
      D.F.pair g (D.S i t) (D.b i t .b) (D.b i t (.col (D.c i t))) = (D.ε i t * D.X i t) • ζ := by
    intro t
    induction t with
    | zero =>
      intro ht
      refine ⟨(one_smul ℤ ζ).symm, ?_⟩
      have h := htri 0 ht _ _ _ (Tri.abc rfl)
      rw [hdead 0 ht _ _ (by simp [Live]) (by simp [Live]), zero_add,
        D.F.pair_symm g (h1 _) (D.b i 0 .a), add_neg_eq_zero] at h
      rw [h, D.X_zero, mul_one]
      exact (one_smul ℤ ζ).symm
    | succ t ih =>
      intro ht
      obtain ⟨z1, z2⟩ := ih (by omega)
      obtain ⟨l1, l2⟩ := loc t (by omega) z1 z2
      have tr : ∀ x, x = Aux.a ∨ x = Aux.b → D.F.pair g (D.S i (t + 1)) (D.b i (t + 1) x)
          (D.b i (t + 1) (.col (D.d i t))) =
          D.η i t • D.F.pair g (D.S i t) (D.b i t x) (D.b i t (.col (D.d i t))) := by
        intro x hx
        have h := ((link_spec ht hx).2.2 H g hg.1).mp (hg.2 _ (Or.inr ⟨i, t, x, ht, hx, rfl⟩))
        unfold Frame.pair
        rw [ite_eq_left (b_lt.mpr (ab_lt hx _)), ite_eq_left (b_lt.mpr (ab_lt hx _)), h]
      rw [c_succ, tr _ (Or.inl rfl), tr _ (Or.inr rfl), l2,
        l1 .a (.col (D.d i t)) (by simp [Live]), smul_smul, smul_smul]
      constructor
      · congr 1
        simp [coef, half, ε]
      · congr 1
        have : 2 * D.X i t - (2 * D.X i t - D.X i (t + 1)) = D.X i (t + 1) := by ring
        rw [this, ← mul_assoc]; rfl
  refine ⟨ζ, ?_, fun t x y h => (loc t h.1 (main t h.1).1 (main t h.1).2).1 x y h.2⟩
  obtain ⟨t, ht⟩ : ∃ t, D.ℓ i = t + 1 := ⟨D.ℓ i - 1, by have := D.ℓ_pos i; omega⟩
  have hlt : t < D.ℓ i := by omega
  have l2 := (loc t hlt (main t hlt).1 (main t hlt).2).2
  have hcd := c_ne_d hlt
  rw [hdead t hlt _ _ (by simp [Live, hcd.symm, ht]) (by simp [Live])] at l2
  have e : 2 * D.X i t - (2 * D.X i t - D.X i (t + 1)) = D.m i := by
    rw [← D.X_last, ht]; ring
  rw [e] at l2
  have l3 := congrArg (fun z => D.ε i t • z) l2
  simp only [smul_zero, smul_smul, ← mul_assoc, ε_sq, one_mul, natCast_zsmul] at l3
  exact l3.symm

end Solutions

/-! ### The universal solution -/

open Classical in
/-- The order to which a generator belongs, and its coefficient. -/
noncomputable def value [Inhabited ι] (D : Setup V s k N A ι) (q : Finset V) : ι × ℤ :=
  if h : ∃ p : ι × ℕ × Aux × Aux, D.LiveAt p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
      q = D.F.face (D.S p.1 p.2.1) {D.b p.1 p.2.1 p.2.2.1, D.b p.1 p.2.1 p.2.2.2} then
    let p := h.choose
    (p.1, (if p.2.2.1 < p.2.2.2 then 1 else -1) * (D.ε p.1 p.2.1 *
      coef (D.c p.1 p.2.1) (D.d p.1 p.2.1) (D.θ p.1 p.2.1) (D.X p.1 p.2.1) p.2.2.1 p.2.2.2))
  else (default, 0)

variable [Inhabited ι]

omit [Fintype V] in
theorem value_live {i : ι} {t : ℕ} {x y : Aux} (h : D.LiveAt i t x y) :
    D.value (D.F.face (D.S i t) {D.b i t x, D.b i t y}) = (i, (if x < y then 1 else -1) *
      (D.ε i t * coef (D.c i t) (D.d i t) (D.θ i t) (D.X i t) x y)) := by
  have hex : ∃ p : ι × ℕ × Aux × Aux, D.LiveAt p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
      D.F.face (D.S i t) {D.b i t x, D.b i t y} = D.F.face (D.S p.1 p.2.1) {D.b p.1 p.2.1 p.2.2.1, D.b p.1 p.2.1 p.2.2.2} :=
    ⟨(i, t, x, y), h, rfl⟩
  unfold value
  rw [dite_eq_left hex]
  obtain ⟨a, b⟩ := hex.choose_spec
  obtain ⟨e1, e2, e3, e4⟩ := decode h a b
  simp only [← e1, ← e2, ← e3, ← e4]

omit [Fintype V] in
theorem value_dead {q : Finset V} (h : q ∉ D.R) : (D.value q).2 = 0 := by
  unfold value
  rw [dite_eq_right]
  rintro ⟨⟨i, t, x, y⟩, h1, h2⟩
  exact h ⟨i, t, x, y, h1, h2⟩

variable [DecidableEq ι]

/-- The universal solution. -/
noncomputable def φ (D : Setup V s k N A ι) (q : Finset V) : ∀ i, ZMod (D.m i) :=
  Pi.single (D.value q).1 ((D.value q).2 : ZMod (D.m (D.value q).1))

omit [Fintype V] in
theorem φ_dead (q : Finset V) (h : q ∉ D.R) : D.φ q = 0 := by
  unfold φ; rw [value_dead h, Int.cast_zero, Pi.single_zero]

omit [Fintype V] in
theorem φ_pair {i : ι} {t : ℕ} (ht : t < D.ℓ i) (x y : Aux) :
    D.F.pair D.φ (D.S i t) (D.b i t x) (D.b i t y) = Pi.single i
      ((D.ε i t * coef (D.c i t) (D.d i t) (D.θ i t) (D.X i t) x y : ℤ) : ZMod (D.m i)) := by
  have live : ∀ x y, D.LiveAt i t x y → D.F.pair D.φ (D.S i t) (D.b i t x) (D.b i t y) = Pi.single i
      ((D.ε i t * coef (D.c i t) (D.d i t) (D.θ i t) (D.X i t) x y : ℤ) : ZMod (D.m i)) := by
    intro x y h
    unfold Frame.pair φ
    rw [value_live h]
    simp only [b_lt]
    split_ifs with hxy
    · rw [one_mul]
    · rw [← Pi.single_neg, ← Int.cast_neg]; congr 2; ring
  have h1 : ∀ M x, D.φ (D.F.face M {x}) = 0 := fun M x => vanish φ_dead M _ (by simp)
  by_cases h : D.LiveAt i t x y
  · exact live x y h
  by_cases h' : D.LiveAt i t y x
  · rw [D.F.pair_symm _ (h1 _) (D.b i t y) (D.b i t x), live y x h', ← Pi.single_neg, ← Int.cast_neg]
    congr 2; unfold coef; ring
  · rw [dead φ_dead ht h h']
    rcases coef_dead (X := D.X i t) (D.digit i t ht) (fun a => h ⟨ht, a⟩) (fun a => h' ⟨ht, a⟩)
      with e | ⟨l, e⟩
    · change coef (D.c i t) (D.d i t) (D.θ i t) (D.X i t) x y = 0 at e
      rw [e, mul_zero, Int.cast_zero, Pi.single_zero]
    · have e0 : 2 * D.X i t - (2 * D.X i t - D.X i (t + 1)) = D.m i := by
        rw [← D.X_last, ← l]; ring
      change coef (D.c i t) (D.d i t) (D.θ i t) (D.X i t) x y = _ ∨
        coef (D.c i t) (D.d i t) (D.θ i t) (D.X i t) x y = _ at e
      rw [e0] at e
      rcases e with e | e <;> rw [e] <;> simp

omit [Fintype V] in
theorem φ_satisfies : Satisfies D.R D.E D.φ := by
  refine ⟨φ_dead, ?_⟩
  rintro f (⟨i, t, x, y, z, ht, h, rfl⟩ | ⟨i, t, x, ht, hx, rfl⟩)
  · obtain ⟨n1, n2, n3⟩ := h.ne (c_ne_d ht)
    rw [D.F.facetSum_tri _ (fun M w hw => vanish φ_dead M w (by omega)) (b_ne n1) (b_ne n2) (b_ne n3),
      φ_pair ht, φ_pair ht, φ_pair ht, ← Pi.single_add, ← Pi.single_add, ← Int.cast_add,
      ← Int.cast_add, ← mul_add, ← mul_add,
      coef_tri (c_ne_d ht) (fun e => by rw [e]; exact D.X_zero i) h, mul_zero, Int.cast_zero,
      Pi.single_zero]
  · rw [(link_spec ht hx).2.2 _ D.φ φ_dead]
    have p : ∀ u M, D.φ (D.F.face M {D.b i u x, D.b i u (.col (D.d i t))}) =
        D.F.pair D.φ M (D.b i u x) (D.b i u (.col (D.d i t))) := by
      intro u M; unfold Frame.pair; rw [ite_eq_left (b_lt.mpr (ab_lt hx _))]
    rw [p, p, φ_pair ht, φ_pair (by omega), ← Pi.single_smul, zsmul_eq_mul, ← Int.cast_mul]
    congr 2
    have hcd := c_ne_d (D := D) (i := i) (t := t) (by omega)
    have e : 2 * D.X i t - D.θ i t = D.X i (t + 1) := by unfold θ; ring
    rw [c_succ, show D.ε i (t + 1) = D.η i t * D.ε i t from rfl, mul_assoc]
    rcases hx with rfl | rfl
    · simp [coef, half]
    · simp [coef, half, hcd.symm, e]

/-! ### Counting -/

omit [Fintype V] [Inhabited ι] [DecidableEq ι] in
theorem ncard_le [Finite V] : D.E.ncard ≤ D.R.ncard := by
  classical
  -- the extra face that corresponds to an oriented live pair
  let r : ι → ℕ → Aux → Aux → Finset V := fun i t x y =>
    match x, y with
    | .a, .col κ => if κ = D.d i t then D.F.face (D.S i t) {D.b i t .a, D.b i t (.col (D.c i t)), D.b i t (.col (D.d i t))}
        else if t = 0 then D.F.face (D.S i t) {D.b i t .a, D.b i t .b, D.b i t (.col (D.c i t))}
        else D.link i (t - 1) .a
    | .b, .p => D.F.face (D.S i t) {D.b i t .b, D.b i t (.col (D.c i t)), D.b i t .p}
    | .q, .col κ => if κ = D.d i t then D.F.face (D.S i t) {D.b i t .q, D.b i t (.col (D.c i t)), D.b i t (.col (D.d i t))}
        else D.F.face (D.S i t) {D.b i t .b, D.b i t .q, D.b i t (.col (D.c i t))}
    | .b, .col κ => if κ = D.d i t then D.link i t .b
        else D.F.face (D.S i t) {D.b i t .b, D.b i t .p, D.b i t (.col (D.d i t))}
    | .p, .col _ => D.F.face (D.S i t) {D.b i t .q, D.b i t .p, D.b i t (.col (D.d i t))}
    | .a, .p => D.F.face (D.S i t) {D.b i t .a, D.b i t (.col (D.c i t)), D.b i t .p}
    | .q, .p => D.F.face (D.S i t) {D.b i t .a, D.b i t .q, D.b i t .p}
    | _, _ => ∅
  let ρ : Finset V → Finset V := fun q =>
    if h : ∃ p : ι × ℕ × Aux × Aux, D.LiveAt p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
      q = D.F.face (D.S p.1 p.2.1) {D.b p.1 p.2.1 p.2.2.1, D.b p.1 p.2.1 p.2.2.2} then
      r h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2 else ∅
  have hρ : ∀ i t x y, D.LiveAt i t x y → r i t x y ∈ ρ '' D.R := by
    intro i t x y h
    refine ⟨_, ⟨i, t, x, y, h, rfl⟩, ?_⟩
    have hex : ∃ p : ι × ℕ × Aux × Aux, D.LiveAt p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
        D.F.face (D.S i t) {D.b i t x, D.b i t y} = D.F.face (D.S p.1 p.2.1) {D.b p.1 p.2.1 p.2.2.1, D.b p.1 p.2.1 p.2.2.2} :=
      ⟨(i, t, x, y), h, rfl⟩
    simp only [ρ]
    rw [dite_eq_left hex]
    obtain ⟨a, b⟩ := hex.choose_spec
    obtain ⟨e1, e2, e3, e4⟩ := decode h a b
    rw [← e1, ← e2, ← e3, ← e4]
  have hsub : D.E ⊆ ρ '' D.R := by
    rintro f (⟨i, t, x, y, z, ht, h, rfl⟩ | ⟨i, t, x, ht, hx, rfl⟩)
    · have hcd := c_ne_d ht
      cases h with
      | acd => simpa [r] using hρ i t .a (.col (D.d i t)) ⟨ht, by simp [Live]⟩
      | bcp => simpa [r] using hρ i t .b .p ⟨ht, by simp [Live]⟩
      | bqc => simpa [r, hcd] using hρ i t .q (.col (D.c i t)) ⟨ht, by simp [Live]⟩
      | qcd => simpa [r] using hρ i t .q (.col (D.d i t)) ⟨ht, by simp [Live]⟩
      | bpd => simpa [r, hcd] using hρ i t .b (.col (D.c i t)) ⟨ht, by simp [Live]⟩
      | qpd => simpa [r] using hρ i t .p (.col (D.d i t)) ⟨ht, by simp [Live]⟩
      | acp h => simpa [r] using hρ i t .a .p ⟨ht, h⟩
      | aqp h => simpa [r] using hρ i t .q .p ⟨ht, h⟩
      | abc h =>
        subst h
        simpa [r, hcd] using hρ i 0 .a (.col (D.c i 0)) ⟨ht, by simp [Live]⟩
    · rcases hx with rfl | rfl
      · have hcd := c_ne_d ht
        rw [c_succ] at hcd
        simpa [r, c_succ, hcd] using
          hρ i (t + 1) .a (.col (D.c i (t + 1))) ⟨ht, by simp [Live]⟩
      · simpa [r] using hρ i t .b (.col (D.d i t)) ⟨by omega, by simp [Live]; omega⟩
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

/-- The complex of the construction. -/
def complex (D : Setup V s k N A ι) : Set (Finset V) := complexOf (k + 2) D.R D.E

omit [Inhabited ι] [DecidableEq ι] in
theorem top_vanishes : Subsingleton (Homology D.complex (k + 3)) := by
  refine homology_top isExtra (fun q hq => R_spec hq) ncard_le ?_
  intro H _ _ g hg q h1 h2
  by_cases hq : q ∈ D.R
  · obtain ⟨i, t, x, y, h, rfl⟩ := hq
    obtain ⟨ζ, z1, z2⟩ := solve hg i
    have hm : (D.m i : ℚ) ≠ 0 := by exact_mod_cast (D.m_pos i).ne'
    have : ζ = 0 := by
      have : (D.m i : ℚ) • ζ = 0 := by rw [← z1]; exact Nat.cast_smul_eq_nsmul ℚ _ _
      exact (smul_eq_zero.mp this).resolve_left hm
    have z3 := z2 t x y h
    rw [this, smul_zero] at z3
    unfold Frame.pair at z3
    split_ifs at z3
    · exact z3
    · exact neg_eq_zero.mp z3
  · exact hg.1 q hq

theorem homology_eq [Fintype ι] : Nonempty (Homology D.complex (k + 2) ≃+ ∀ i, ZMod (D.m i)) := by
  refine homology_iso isExtra D.m (fun q hq => R_spec hq) (fun q => (D.value q).2)
    (fun q => (D.value q).1) φ_satisfies ?_ ?_
  · intro H _ g hg
    choose ζ z1 z2 using fun i => solve hg i
    refine ⟨ζ, z1, fun q _ _ => ?_⟩
    by_cases hq : q ∈ D.R
    · obtain ⟨i, t, x, y, h, rfl⟩ := hq
      have := z2 i t x y h
      rw [value_live h]
      unfold Frame.pair at this
      simp only [b_lt] at this
      split_ifs at this ⊢
      · rw [one_mul]; exact this
      · rw [neg_one_mul, neg_smul, ← this, neg_neg]
    · rw [hg.1 q hq, value_dead hq, zero_smul]
  · intro i
    have h : D.LiveAt i 0 .a (.col (D.c i 0)) := ⟨D.ℓ_pos i, by simp [Live]⟩
    refine ⟨_, ⟨i, 0, _, _, h, rfl⟩, ?_, ?_⟩
    · rw [value_live h]
    · rw [value_live h]
      have : Aux.a < .col (D.c i 0) := (by decide : ∀ d : Color, Aux.a < .col d) _
      simp [this, coef, half, ε]

end Setup

end HomotopyTypes.Blocks

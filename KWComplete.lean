module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Topology.Neighborhoods
public import Mathlib.Topology.Continuous
public import Mathlib.Data.Nat.Find
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.ContinuousMap.Compact
@[expose] public section


/- KWBase.lean -/
section
/-! Finite laws are expectation functionals represented by normalized lists.
    Equality merges repeated positions and forgets ordering and zero weights. -/
noncomputable section
open scoped Classical
open Finset
namespace KW
universe u
variable {E : Type u} {n : ℕ}
abbrev Law (E : Type u) := (E → ℝ) → ℝ
def valid (a : Fin n → ℝ) : Prop := (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1
abbrev Row (E : Type u) (n : ℕ) :=
  {p : (Fin n → E) × (Fin n → ℝ) // valid p.2}
def pos (r : Row E n) := r.val.1
def wt (r : Row E n) := r.val.2
def law (r : Row E n) : Law E := fun g => ∑ i, wt r i * g (pos r i)
def mass (μ : Law E) (A : Set E) := μ (fun x => if x ∈ A then 1 else 0)
def atom (μ : Law E) (x : E) := mass μ {x}
def cap (n : ℕ) (μ : Law E) := ∃ r : Row E n, law r = μ
def supports (μ : Law E) (A : Set E) := ∀ x, 0 < atom μ x → x ∈ A
def cut (n : ℕ) : ℝ := 1 / (2 * (n:ℝ))

theorem nn (r : Row E n) (i) : 0 ≤ wt r i := r.property.1 i
theorem norm (r : Row E n) : ∑ i, wt r i = 1 := r.property.2
theorem one (r : Row E n) (i) : wt r i ≤ 1 :=
  (single_le_sum (f := wt r) (fun j _ => nn r j) (mem_univ i)).trans_eq (norm r)
theorem count_pos (r : Row E n) : 0 < n := by
  cases n with
  | zero =>
    have h := norm r
    simp at h
  | succ n => exact Nat.succ_pos _
theorem cut_pos (hn : 0 < n) : 0 < cut n :=
  div_pos one_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hn))

theorem mass_eq (r : Row E n) (A : Set E) :
    mass (law r) A = ∑ i, if pos r i ∈ A then wt r i else 0 := by
  simp [mass, law, mul_ite]
theorem mass_nn (r : Row E n) (A : Set E) : 0 ≤ mass (law r) A := by
  rw [mass_eq]
  exact sum_nonneg fun i _ => by split <;> simp [nn]
theorem mass_ge (r : Row E n) (i) {A : Set E} (h : pos r i ∈ A) :
    wt r i ≤ mass (law r) A := by
  rw [mass_eq]
  have e := single_le_sum
    (f := fun j => if pos r j ∈ A then wt r j else 0)
    (fun j _ => by split <;> simp [nn]) (mem_univ i)
  simpa only [ite_eq_left h] using e
theorem wt_le_atom (r : Row E n) (i) : wt r i ≤ atom (law r) (pos r i) :=
  mass_ge r i (Set.mem_singleton _)
theorem atom_le_one (r : Row E n) (x) : atom (law r) x ≤ 1 := by
  unfold atom
  rw [mass_eq, ← norm r]
  exact sum_le_sum fun i _ => by split <;> simp [nn]
theorem atom_index (r : Row E n) {x} (h : 0 < atom (law r) x) :
    ∃ i, pos r i = x ∧ 0 < wt r i := by
  by_contra! he
  apply (not_le.mpr h)
  unfold atom
  rw [mass_eq]
  apply sum_nonpos
  intro i _
  split
  · next hx => exact he i (Set.mem_singleton_iff.mp hx)
  · exact le_rfl

theorem frozen_sum (r : Row E n) (g : E → ℝ) (s : Finset E)
    (hs : ∀ i, pos r i ∈ s) :
    law r g = ∑ x ∈ s, atom (law r) x * g x := by
  simp only [atom, mass_eq, Set.mem_singleton_iff, sum_mul]
  rw [sum_comm]
  unfold law
  refine sum_congr rfl fun i _ => ?_
  simp [ite_mul, hs]

theorem ext_law {m : ℕ} (r : Row E n) (s : Row E m)
    (h : ∀ x, atom (law r) x = atom (law s) x) : law r = law s := by
  funext g
  let t := univ.image (pos r) ∪ univ.image (pos s)
  rw [frozen_sum r g t (fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ i))),
      frozen_sum s g t (fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i)))]
  simp only [h]

def raw (r : Row E n) (v : E → ℝ) (i : Fin n) := wt r i * v (pos r i)
def adjust (μ : Law E) (v : E → ℝ) : Law E :=
  fun g => (μ v)⁻¹ * μ (fun x => v x * g x)
theorem sharp_bound (r : Row E n) (v : E → ℝ)
    (hv : ∀ i, wt r i - cut n ≤ v (pos r i)) : cut n ≤ law r v := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (count_pos r)
  have hc : (n:ℝ) * (2 * cut n) = 1 := by
    unfold cut
    field_simp
  have e : ∑ i, (3 * cut n * wt r i - (2 * cut n)^2) ≤ law r v := by
    refine sum_le_sum fun i _ => ?_
    have w := mul_le_mul_of_nonneg_left (hv i) (nn r i)
    nlinarith [sq_nonneg (wt r i - 2 * cut n)]
  rw [sum_sub_distrib, ← mul_sum, norm, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at e
  nlinarith [congrArg (fun x : ℝ => x * (2 * cut n)) hc]

theorem cap_adjust (r : Row E n) (v : E → ℝ)
    (hv : ∀ x, 0 ≤ v x) (hz : 0 < law r v) : cap n (adjust (law r) v) := by
  let b := fun i => (law r v)⁻¹ * raw r v i
  have hb : valid b := by
    constructor
    · exact fun i => mul_nonneg (inv_nonneg.mpr hz.le) (mul_nonneg (nn r i) (hv _))
    · change ∑ i, (law r v)⁻¹ * raw r v i = 1
      rw [← mul_sum]
      exact inv_mul_cancel₀ hz.ne'
  refine ⟨⟨(pos r, b), hb⟩, ?_⟩
  funext g
  change ∑ i, b i * g (pos r i) =
    (law r v)⁻¹ * ∑ i, wt r i * (v (pos r i) * g (pos r i))
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by simp only [b, raw, mul_assoc]

theorem support_adjust (r : Row E n) (v : E → ℝ)
    (hv : ∀ x, 0 ≤ v x) (hz : 0 < law r v) (x : E)
    (hx : 0 < atom (adjust (law r) v) x) : 0 < atom (law r) x := by
  have e : atom (adjust (law r) v) x = (law r v)⁻¹ * (v x * atom (law r) x) := by
    unfold atom mass adjust
    congr 1
    unfold law
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : pos r i = x
    · simp [h, mul_comm]
    · simp [h]
  rw [e] at hx
  by_contra! he
  exact (not_le.mpr hx) (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hz.le)
    (mul_nonpos_of_nonneg_of_nonpos (hv _) he))
end KW
end
end

/- KWNear.lean -/
section
/-! The two enlargement inequalities on a finite law.
    Using all sets is equivalent to testing finite sets, hence also Borel sets. -/
noncomputable section
open scoped Classical
open Finset
namespace KW
universe u
variable {E : Type u} {n m : ℕ}
structure Geo (E : Type u) where
  d : E → E → ℝ
  self : ∀ x, d x x = 0
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  sep : ∀ x y, x ≠ y → 0 < d x y
namespace Geo
variable (D : Geo E)
theorem nonneg (x y : E) : 0 ≤ D.d x y := by
  by_cases h : x = y
  · simp [h, D.self]
  · exact (D.sep _ _ h).le
def grow (A : Set E) (e : ℝ) : Set E := {y | ∃ x ∈ A, D.d x y < e}
def ball (x : E) (e : ℝ) : Set E := {y | D.d x y < e}
def side (μ ν : Law E) (e : ℝ) : Prop :=
  ∀ A B : Set E, (∀ x ∈ A, ∀ y, D.d x y < e → y ∈ B) → mass μ A ≤ mass ν B + e
def near (μ ν : Law E) (e : ℝ) := D.side μ ν e ∧ D.side ν μ e
variable {D} {μ ν τ : Law E} {e f : ℝ}

theorem mass_mono (r : Row E n) {A B : Set E} (h : A ⊆ B) :
    mass (law r) A ≤ mass (law r) B := by
  rw [mass_eq, mass_eq]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : pos r i ∈ A
  · simp [hi, h hi]
  · simp only [ite_eq_right hi]
    split <;> simp [nn]

theorem side_iff_finite (D : Geo E) (r : Row E n) (s : Row E m) (e : ℝ) :
    D.side (law r) (law s) e ↔
      ∀ A : Set E, A.Finite → mass (law r) A ≤ mass (law s) (D.grow A e) + e := by
  constructor
  · exact fun h A _ => h A _ fun x hx y hy => ⟨x, hx, hy⟩
  intro h A B hAB
  let C := A ∩ Set.range (pos r)
  have he : mass (law r) A = mass (law r) C := by
    rw [mass_eq, mass_eq]
    refine sum_congr rfl fun i _ => ?_
    simp [C]
  have sub : D.grow C e ⊆ B := by
    rintro y ⟨x, hx, hy⟩
    exact hAB x hx.1 y hy
  rw [he]
  exact (h C ((Set.finite_range _).subset Set.inter_subset_right)).trans
    (add_le_add_left (mass_mono s sub) e)

theorem self_near (D : Geo E) (r : Row E n) (he : 0 < e) : D.near (law r) (law r) e := by
  suffices h : D.side (law r) (law r) e from ⟨h,h⟩
  intro A B hab
  exact (mass_mono r (A := A) (B := B) fun x hx => hab x hx x (by simpa [D.self] using he)).trans
    (le_add_of_nonneg_right he.le)

theorem side.trans (h : D.side μ ν e) (k : D.side ν τ f) :
    D.side μ τ (e + f) := by
  intro A B hab
  have h₁ := h A (D.grow A e) fun x hx y hy => ⟨x,hx,hy⟩
  have h₂ : mass ν (D.grow A e) ≤ mass τ B + f := by
    apply k
    rintro y ⟨x,hx,hy⟩ z hz
    exact hab x hx z ((D.tri x y z).trans_lt (add_lt_add hy hz))
  linarith

theorem near.trans (h : D.near μ ν e) (k : D.near ν τ f) :
    D.near μ τ (e + f) :=
  ⟨h.1.trans k.1, by rw [add_comm]; exact k.2.trans h.2⟩
theorem near.flip (h : D.near μ ν e) : D.near ν μ e := ⟨h.2,h.1⟩
theorem near.mono (h : D.near μ ν e) (hef : e ≤ f) : D.near μ ν f := by
  have H : ∀ a b, D.side a b e → D.side a b f := by
    intro a b hab A B ha
    have := hab A B fun x hx y hy => ha x hx y (hy.trans_le hef)
    linarith
  exact ⟨H _ _ h.1,H _ _ h.2⟩

theorem mass_empty (r : Row E n) : mass (law r) ∅ = 0 := by simp [mass_eq]
theorem off_row (r : Row E n) (A : Set E) (h : ∀ i, pos r i ∉ A) :
    mass (law r) A = 0 := by simp [mass_eq,h]
theorem far (r : Row E n) (h : D.side μ (law r) e) {x : E} {a : ℝ}
    (hf : ∀ i, a + e ≤ D.d x (pos r i)) : mass μ (D.ball x a) ≤ e := by
  have he : mass (law r) (D.grow (D.ball x a) e) = 0 := by
    refine off_row r _ fun i => ?_
    rintro ⟨y,hy,hi⟩
    exact (not_lt.mpr (hf i)) ((D.tri x y _).trans_lt (add_lt_add hy hi))
  have := h (D.ball x a) (D.grow (D.ball x a) e) fun y hy z hz => ⟨y,hy,hz⟩
  rwa [he,zero_add] at this

theorem compare_rows (D : Geo E) (r s : Row E n)
    (hx : ∀ i, wt r i ≠ 0 → D.d (pos r i) (pos s i) < e)
    (hw : ∑ i, |wt r i - wt s i| ≤ e) : D.near (law r) (law s) e := by
  have aux : ∀ A B : Set E,
      (∀ i, wt r i ≠ 0 → pos r i ∈ A → pos s i ∈ B) →
        mass (law r) A ≤ mass (law s) B + e := by
    intro A B hab
    rw [mass_eq,mass_eq]
    apply le_trans _ (add_le_add_right hw _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h1 := le_abs_self (wt r i - wt s i)
    have h2 := abs_nonneg (wt r i - wt s i)
    have h3 := nn s i
    split
    · next hi =>
        by_cases h : wt r i = 0
        · split <;> linarith
        · rw [ite_eq_left (hab i h hi)]; linarith
    · split <;> linarith
  constructor
  · exact fun A B hab => aux A B fun i hi hA => hab _ hA _ (hx i hi)
  intro A B hab
  rw [mass_eq,mass_eq]
  apply le_trans _ (add_le_add_right hw _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h1 := neg_le_abs (wt r i - wt s i)
  have h2 := abs_nonneg (wt r i - wt s i)
  have h3 := nn r i
  split
  · next hi =>
      by_cases h : wt r i = 0
      · split <;> linarith
      · have hB := hab _ hi (pos r i) (by rw [D.sym]; exact hx i h)
        rw [ite_eq_left hB]; linarith
  · split <;> linarith
end Geo
end KW
end
end

/- KWScore.lean -/
section
/-! All-radius open-ball regularizer. The score can be discontinuous at
    vanishing atoms. The estimate below uses the mass of the target atom. -/
noncomputable section
open scoped Classical
open Finset
namespace KW.Geo
universe u
variable {E : Type u} {n m : ℕ} (D : Geo E)
def good (μ : Law E) (x : E) : Set ℝ :=
  {t | t ≤ 1 ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → t * a ≤ mass μ (D.ball x a)}
def score (μ : Law E) (x : E) := sSup (D.good μ x)
def factor (n : ℕ) (μ : Law E) (x : E) := max (D.score μ x - cut n) 0
def reg (n : ℕ) (μ : Law E) := adjust μ (D.factor n μ)

theorem good_bdd (μ : Law E) (x : E) : BddAbove (D.good μ x) :=
  ⟨1, fun _ ht => ht.1⟩
theorem atom_ball (r : Row E n) (x : E) {a : ℝ} (ha : 0 < a) :
    atom (law r) x ≤ mass (law r) (D.ball x a) := by
  apply mass_mono
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  change D.d x y < a
  rwa [hy,D.self]
theorem good_atom (r : Row E n) (x : E) : atom (law r) x ∈ D.good (law r) x := by
  refine ⟨atom_le_one r x, fun a ha ha' => ?_⟩
  exact (mul_le_of_le_one_right (mass_nn r {x}) ha').trans (D.atom_ball r x ha)
theorem atom_score (r : Row E n) (x : E) : atom (law r) x ≤ D.score (law r) x :=
  le_csSup (D.good_bdd _ _) (D.good_atom r x)
theorem score_nn (r : Row E n) (x : E) : 0 ≤ D.score (law r) x :=
  (mass_nn r {x}).trans (D.atom_score r x)
theorem score_one (r : Row E n) (x : E) : D.score (law r) x ≤ 1 :=
  csSup_le ⟨_, D.good_atom r x⟩ (fun _ ht => ht.1)
theorem score_ball (r : Row E n) (x : E) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    D.score (law r) x * a ≤ mass (law r) (D.ball x a) := by
  apply (le_div_iff₀ ha).mp
  exact csSup_le ⟨_,D.good_atom r x⟩ fun t ht => (le_div_iff₀ ha).mpr (ht.2 a ha ha')

theorem factor_nn (n : ℕ) (μ : Law E) (x : E) : 0 ≤ D.factor n μ x :=
  le_max_right _ _
theorem factor_one (r : Row E n) (x : E) : D.factor n (law r) x ≤ 1 :=
  max_le (sub_le_self _ (cut_pos (count_pos r)).le |>.trans (D.score_one r x)) zero_le_one
theorem denom (r : Row E n) : cut n ≤ law r (D.factor n (law r)) :=
  sharp_bound r _ fun i =>
    (sub_le_sub ((wt_le_atom r i).trans (D.atom_score r _)) (le_refl (cut n))).trans
      (le_max_left _ _)

theorem denom_pos (r : Row E n) : 0 < law r (D.factor n (law r)) :=
  (cut_pos (count_pos r)).trans_le (D.denom r)
theorem reg_cap {μ : Law E} (h : cap n μ) : cap n (D.reg n μ) := by
  obtain ⟨r,rfl⟩ := h
  exact cap_adjust r _ (D.factor_nn n _) (D.denom_pos r)
theorem reg_support {μ : Law E} (h : cap n μ) {A : Set E} (hA : supports μ A) :
    supports (D.reg n μ) A := by
  obtain ⟨r,rfl⟩ := h
  exact fun x hx => hA x (support_adjust r _ (D.factor_nn n _) (D.denom_pos r) x hx)

variable {D}
theorem stability (r : Row E n) (s : Row E m) {e b : ℝ} (he : 0 < e)
    (h : D.side (law r) (law s) e) {x y : E}
    (hb : 0 < b) (hby : b ≤ atom (law s) y) :
    D.score (law r) x - (D.d x y + 2 * e) / b ≤ D.score (law s) y := by
  let q := (D.d x y + 2 * e) / b
  have hq : 0 ≤ q := div_nonneg (by linarith [D.nonneg x y]) hb.le
  have ht : D.score (law r) x - q ≤ 1 :=
    (sub_le_self _ hq).trans (D.score_one r x)
  apply le_csSup (D.good_bdd _ _)
  refine ⟨ht, fun a ha ha' => ?_⟩
  change (D.score (law r) x - q) * a ≤ _
  by_cases hsmall : a ≤ b
  · exact (mul_le_of_le_one_left ha.le ht).trans
      (hsmall.trans (hby.trans (D.atom_ball s y ha)))
  have hqa : D.d x y + 2 * e ≤ q * a := by
    calc
      _ = q * b := (div_mul_cancel₀ _ hb.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) hq
  let z := a - D.d x y - e
  have hz : z ≤ 1 := by unfold z; linarith [D.nonneg x y]
  have hloss : D.score (law r) x * (D.d x y + e) ≤ D.d x y + e :=
    mul_le_of_le_one_left (add_nonneg (D.nonneg _ _) he.le) (D.score_one r x)
  by_cases hz' : 0 < z
  · have hsub : mass (law r) (D.ball x z) ≤ mass (law s) (D.ball y a) + e := by
      apply h
      intro u hu v hv
      change D.d x u < a - D.d x y - e at hu
      change D.d y v < a
      linarith [D.tri y x u, D.tri y u v, D.sym y x]
    have hl := (D.score_ball r x hz' hz).trans hsub
    unfold z at hl
    linarith
  · have hl := mul_nonpos_of_nonneg_of_nonpos (D.score_nn r x) (le_of_not_gt hz')
    unfold z at hl
    linarith [mass_nn s (D.ball y a)]

theorem no_escape (r : Row E n) (s : Row E m) {e a : ℝ}
    (h : D.side (law r) (law s) e) (ha : 0 < a) (ha' : a ≤ 1)
    (he : e ≤ cut n * a) (x : E) (hx : D.factor n (law r) x ≠ 0) :
    ∃ i, D.d x (pos s i) < a + e := by
  by_contra! hf
  have hl := ((D.score_ball r x ha ha').trans (far s h hf)).trans he
  have hle := le_of_mul_le_mul_right hl ha
  exact hx (max_eq_right (sub_nonpos.mpr hle))
end KW.Geo
end
end

/- KWLimit.lean -/
section
/-! Uniqueness of finite LP limits, extraction of fixed nearest labels and
    quantitative localization. No separability or completeness of E. -/
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace KW.Geo
universe u
variable {E : Type u} {n m : ℕ} (D : Geo E)

def tends (f : ℕ → Law E) (μ : Law E) :=
  ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, D.near (f j) μ e
def atPoint (f : ℕ → E) (x : E) :=
  ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, D.d (f j) x < e

theorem gap (s : Row E n) (x : E) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, D.d x (pos s i) < a → pos s i = x := by
  let p : Fin n → ℝ := fun i => if pos s i = x then 1 else D.d x (pos s i)
  obtain ⟨k,_,hk⟩ := univ.exists_min_image p ⟨⟨0,count_pos s⟩,mem_univ _⟩
  refine ⟨p k, ?_, fun i hi => ?_⟩
  · unfold p
    split
    · exact one_pos
    · next h => exact D.sep _ _ (Ne.symm h)
  · by_contra h
    have := hk i (mem_univ i)
    exact not_le.mpr hi (by simpa only [p,ite_eq_right h] using this)

theorem side_unique (r : Row E n) (s : Row E m)
    (h : ∀ e : ℝ, 0 < e → D.side (law r) (law s) e) (x : E) :
    atom (law r) x ≤ atom (law s) x := by
  obtain ⟨a,ha,hg⟩ := D.gap s x
  have he : mass (law s) (D.ball x a) = atom (law s) x := by
    unfold atom
    rw [mass_eq,mass_eq]
    refine sum_congr rfl fun i _ => ?_
    have iff : pos s i ∈ D.ball x a ↔ pos s i = x :=
      ⟨hg i, fun eq => by change D.d x _ < _; rwa [eq,D.self]⟩
    simp only [iff,Set.mem_singleton_iff]
  apply le_of_forall_pos_le_add
  intro e he'
  have t := h (min e a) (lt_min he' ha) {x} (D.ball x a)
    (fun z hz y hy => by
      rw [Set.mem_singleton_iff] at hz
      subst z
      exact hy.trans_le (min_le_right _ _))
  rw [he] at t
  exact t.trans (add_le_add_right (min_le_left _ _) _)

variable {D} {f : ℕ → Law E} {μ : Law E}
theorem tends.sub (h : D.tends f μ) {φ : ℕ → ℕ} (hp : StrictMono φ) :
    D.tends (fun j => f (φ j)) μ :=
  fun e he => hp.tendsto_atTop.eventually (h e he)

theorem tends.unique (r : Row E n) (s : Row E m)
    (h : D.tends f (law r)) (k : D.tends f (law s)) : law r = law s := by
  have hnear : ∀ e : ℝ, 0 < e → D.near (law r) (law s) e := by
    intro e he
    obtain ⟨j,hj,kj⟩ := ((h (e/2) (half_pos he)).and (k (e/2) (half_pos he))).exists
    simpa only [add_halves] using hj.flip.trans kj
  exact ext_law r s fun x => le_antisymm
    (D.side_unique r s (fun e he => (hnear e he).1) x)
    (D.side_unique s r (fun e he => (hnear e he).2) x)

theorem constant_subseq {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x, ∀ j, f (φ j) = x := by
  obtain ⟨x,hx⟩ := Finite.exists_infinite_fiber f
  have hg : ∀ N : ℕ, ∃ j > N, f j = x := by
    intro N
    by_contra! h
    apply (Set.infinite_coe_iff.mp hx)
    refine (Finset.finite_toSet (Finset.range (N+1))).subset ?_
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt fun hn => h j hn hj))
  obtain ⟨φ,hφ,hj⟩ := Nat.exists_strictMono_subsequence hg
  exact ⟨φ,hφ,x,hj⟩

theorem anchors (D : Geo E) (s : Row E m) (R : ℕ → Row E n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p : Fin n → E, ∀ j i k,
        D.d (pos (R (φ j)) i) (p i) ≤ D.d (pos (R (φ j)) i) (pos s k) := by
  have hh : ∀ j i, ∃ k, ∀ l,
      D.d (pos (R j) i) (pos s k) ≤ D.d (pos (R j) i) (pos s l) := by
    intro j i
    obtain ⟨k,_,h⟩ := univ.exists_min_image
      (fun l => D.d (pos (R j) i) (pos s l)) ⟨⟨0,count_pos s⟩,mem_univ _⟩
    exact ⟨k,fun l => h l (mem_univ l)⟩
  choose c hc using hh
  obtain ⟨φ,hφ,b,hb⟩ := constant_subseq c
  refine ⟨φ,hφ,fun i => pos s (b i),fun j i k => ?_⟩
  change D.d _ (pos s (b i)) ≤ _
  rw [← hb j]
  exact hc _ _ _

theorem localize {R : ℕ → Row E n} {s : Row E m} {p : Fin n → E}
    (h : D.tends (fun j => law (R j)) (law s))
    (hp : ∀ j i k, D.d (pos (R j) i) (p i) ≤ D.d (pos (R j) i) (pos s k))
    (i : Fin n) {b : ℝ} (hb : 0 < b) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ j in atTop, b ≤ D.score (law (R j)) (pos (R j) i) →
      D.d (pos (R j) i) (p i) < a := by
  let u := min (a / 2) 1
  have hu : 0 < u := lt_min (half_pos ha) one_pos
  let e := min (a / 2) (b * u / 2)
  have he : 0 < e := lt_min (half_pos ha) (half_pos (mul_pos hb hu))
  have heu : e < b * u := (min_le_right _ _).trans_lt (half_lt_self (mul_pos hb hu))
  have hsum : u + e ≤ a :=
    (add_le_add (min_le_left _ _) (min_le_left _ _)).trans_eq (add_halves a)
  filter_upwards [h e he] with j hj ht
  by_contra! hf
  have hf' := far s hj.1 (x := pos (R j) i) (a := u)
    fun k => hsum.trans (hf.trans (hp j i k))
  have hlow := (mul_le_mul_of_nonneg_right ht hu.le).trans
    (D.score_ball (R j) _ hu (min_le_right _ _))
  exact not_le.mpr heu (hlow.trans hf')

def moved (D : Geo E) (r : Row E n) (p : Fin n → E) (i : Fin n) : E :=
  if D.factor n (law r) (pos r i) = 0 then p i else pos r i

theorem moved_limit {R : ℕ → Row E n} {s : Row E m} {p : Fin n → E}
    (h : D.tends (fun j => law (R j)) (law s))
    (hp : ∀ j i k, D.d (pos (R j) i) (p i) ≤ D.d (pos (R j) i) (pos s k))
    (i : Fin n) : D.atPoint (fun j => D.moved (R j) p i) (p i) := by
  intro a ha
  filter_upwards [localize h hp i (cut_pos (count_pos (R 0))) ha] with j hj
  unfold moved
  split
  · rwa [D.self]
  · next hne =>
      apply hj
      by_contra! hlt
      exact hne (max_eq_right (sub_nonpos.mpr hlt.le))
end KW.Geo
end
end

/- KWSequence.lean -/
section
/-! Elementary real sequence interface for the finite list proof. -/
noncomputable section
open scoped Classical
open Filter Finset
namespace KW

def lim (u : ℕ → ℝ) (b : ℝ) :=
  ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, |u j - b| < e

variable {u v : ℕ → ℝ} {a b : ℝ}
theorem lim.subseq (hu : lim u a) {φ : ℕ → ℕ} (hp : StrictMono φ) :
    lim (fun i => u (φ i)) a := fun e he => hp.tendsto_atTop.eventually (hu e he)

theorem lim.const (a : ℝ) : lim (fun _ => a) a :=
  fun e he => Eventually.of_forall fun _ => by simpa using he

theorem lim.unique (hu : lim u a) (hv : lim u b) : a = b := by
  by_contra h
  have ht := half_pos (abs_pos.mpr (sub_ne_zero.mpr h))
  obtain ⟨_,h1,h2⟩ := ((hu _ ht).and (hv _ ht)).exists
  rw [abs_lt] at h1 h2
  rcases abs_cases (a-b) with h | h <;> linarith

theorem lim.plus (hu : lim u a) (hv : lim v b) :
    lim (fun j => u j + v j) (a+b) := by
  intro e he
  filter_upwards [hu _ (half_pos he), hv _ (half_pos he)] with j hj hk
  rw [abs_lt] at hj hk ⊢
  constructor <;> linarith

theorem lim.sum {ι : Type*} (s : Finset ι) (f : ℕ → ι → ℝ) (g : ι → ℝ)
    (h : ∀ i, lim (fun j => f j i) (g i)) :
    lim (fun j => ∑ i ∈ s, f j i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using lim.const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).plus ih

theorem lim.err (hu : lim u a) : lim (fun j => |a - u j|) 0 := by
  intro e he
  filter_upwards [hu e he] with j hj
  simpa only [sub_zero,abs_abs,abs_sub_comm a] using hj

theorem lim.nonneg (hu : lim u a) (hn : ∀ j, 0 ≤ u j) : 0 ≤ a := by
  by_contra! h
  obtain ⟨j,hj⟩ := (hu _ (neg_pos.mpr h)).exists
  linarith [le_abs_self (u j-a),hn j]

theorem lim.above (hu : lim u a) (h : b < a) : ∀ᶠ j in atTop, b < u j := by
  filter_upwards [hu _ (sub_pos.mpr h)] with j hj
  linarith [(abs_lt.mp hj).1]

theorem lim.prod01 (hu : lim u a) (hv : lim v b) (ha : |a| ≤ 1) (hb : ∀ j, |v j| ≤ 1) :
    lim (fun j => u j * v j) (a*b) := by
  intro e he
  filter_upwards [hu _ (half_pos he),hv _ (half_pos he)] with j hj hk
  calc
    |u j * v j - a*b| = |(u j-a)*v j + a*(v j-b)| := by ring_nf
    _ ≤ |(u j-a)*v j| + |a*(v j-b)| := abs_add_le _ _
    _ ≤ |u j-a| + |v j-b| := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hb j))
        (mul_le_of_le_one_left (abs_nonneg _) ha)
    _ < e := by linarith

theorem lim.normalized {z : ℕ → ℝ} {Z c : ℝ}
    (hu : lim u a) (hz : lim z Z) (hc : 0 < c)
    (hlo : ∀ j, c ≤ z j) (hZ : 0 < Z) (ha : |Z⁻¹ * a| ≤ 1) :
    lim (fun j => (z j)⁻¹ * u j) (Z⁻¹*a) := by
  intro e he
  have hp := half_pos (mul_pos hc he)
  filter_upwards [hu _ hp,hz _ hp] with j hj hk
  have hjp := hc.trans_le (hlo j)
  apply lt_of_mul_lt_mul_left _ hjp.le
  rw [← abs_of_pos hjp, ← abs_mul, abs_of_pos hjp]
  have hident : z j * ((z j)⁻¹ * u j - Z⁻¹ * a) = u j - a - (z j - Z) * (Z⁻¹ * a) := by
    rw [mul_sub,mul_inv_cancel_left₀ hjp.ne',sub_mul, mul_inv_cancel_left₀ hZ.ne']
    ring
  rw [hident]
  calc
    _ ≤ |u j-a| + |(z j - Z)*(Z⁻¹*a)| := abs_sub _ _
    _ ≤ |u j-a| + |z j - Z| := by
      rw [abs_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) ha)
    _ < c * e := by linarith
    _ ≤ z j * e := mul_le_mul_of_nonneg_right (hlo j) he.le

def rad (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)
theorem rad_pos (j : ℕ) : 0 < rad j :=
  div_pos one_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) one_pos)
theorem rad_small {a : ℝ} (ha : 0 < a) : ∀ᶠ j in atTop, rad j < a := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt ha
  filter_upwards [eventually_ge_atTop k] with j hj
  exact lt_of_le_of_lt (one_div_le_one_div_of_le
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos)
    (add_le_add_left (Nat.cast_le.mpr hj) 1)) hk

theorem real_subseq (v : ℕ → ℝ) (hn : ∀ i, 0 ≤ v i) (ho : ∀ i, v i ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a, lim (fun j => v (φ j)) a := by
  let S : Set ℝ := {t | ∀ N : ℕ, ∃ j > N, t ≤ v j}
  have hS : S.Nonempty := ⟨0,fun N => ⟨N+1,by omega,hn _⟩⟩
  have hB : BddAbove S := by
    refine ⟨1,fun t ht => ?_⟩
    obtain ⟨j,_,hj⟩ := ht 0
    exact hj.trans (ho j)
  let a := sSup S
  have hit : ∀ (e : ℝ), 0 < e → ∀ N : ℕ, ∃ j > N, |v j - a| < e := by
    intro e he N
    have high : a + e ∉ S := by
      intro hx
      exact (not_le.mpr (lt_add_of_pos_right a he)) (le_csSup hB hx)
    change ¬∀ k : ℕ, ∃ j > k, a + e ≤ v j at high
    push Not at high
    obtain ⟨k,hk⟩ := high
    obtain ⟨t,ht,ht'⟩ := exists_lt_of_lt_csSup hS (show a-e < sSup S from sub_lt_self a he)
    obtain ⟨j,hj,hj'⟩ := ht (max k N)
    obtain ⟨hjk,hjn⟩ := max_lt_iff.mp hj
    exact ⟨j,hjn,abs_lt.mpr ⟨by linarith,by linarith [hk j hjk]⟩⟩
  choose f hf hf' using fun n k => hit (rad n) (rad_pos n) k
  let φ := Nat.rec (motive := fun _ => ℕ) (f 0 0) (fun n i => f (n+1) i)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun i => hf (i+1) (φ i)
  have he : ∀ j, |v (φ j)-a| < rad j := by
    intro j
    cases j with
    | zero => exact hf' 0 0
    | succ j => exact hf' (j+1) (φ j)
  refine ⟨φ,hφ,a,fun e he' => ?_⟩
  filter_upwards [rad_small he'] with j hj
  exact (he j).trans hj

theorem vector_subseq {n : ℕ} (v : ℕ → Fin n → ℝ)
    (hn : ∀ j i, 0 ≤ v j i) (ho : ∀ j i, v j i ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a : Fin n → ℝ, ∀ i, lim (fun j => v (φ j) i) (a i) := by
  suffices h : ∀ s : Finset (Fin n), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ a : Fin n → ℝ, ∀ i ∈ s, lim (fun j => v (φ j) i) (a i) by
    simpa only [mem_univ,true_implies] using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,fun _ => 0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨φ,hφ,a,ha⟩ := ih
    obtain ⟨ψ,hψ,b,hb⟩ := real_subseq (fun j => v (φ j) i)
      (fun j => hn _ _) (fun j => ho _ _)
    refine ⟨φ ∘ ψ,hφ.comp hψ,fun l => if l = i then b else a l,fun l hl => ?_⟩
    by_cases h : l = i
    · subst l
      simp only [ite_true,Function.comp_apply]
      exact hb
    · simp only [ite_eq_right h]
      exact (ha l ((mem_insert.mp hl).resolve_left h)).subseq hψ
end KW
end
end

/- KWLists.lean -/
section
noncomputable section
open scoped Classical
open Filter Finset
namespace KW.Geo
universe u
variable {E : Type u} {n m : ℕ} (D : Geo E)
def listLimit (R : ℕ → Row E n) (r : Row E n) :=
  (∀ i, lim (fun j => wt (R j) i) (wt r i)) ∧
  (∀ i, D.atPoint (fun j => pos (R j) i) (pos r i))
variable {D} {R : ℕ → Row E n} {r : Row E n}

theorem weak_limit (hw : ∀ i, lim (fun j => wt (R j) i) (wt r i))
    (hx : ∀ i, wt r i ≠ 0 → D.atPoint (fun j => pos (R j) i) (pos r i)) :
    D.tends (fun j => law (R j)) (law r) := by
  intro e he
  have hs := lim.sum univ (fun j i => |wt r i - wt (R j) i|)
    (fun _ => 0) (fun i => (hw i).err)
  have hd : ∀ᶠ j in atTop, ∀ i, wt r i ≠ 0 → D.d (pos r i) (pos (R j) i) < e := by
    apply eventually_all.mpr
    intro i
    by_cases h : wt r i = 0
    · exact Eventually.of_forall (fun _ hi => (hi h).elim)
    filter_upwards [hx i h e he] with j hj _
    rwa [D.sym]
  filter_upwards [hd,hs e he] with j hj hk
  simp only [sum_const_zero, sub_zero] at hk
  exact (D.compare_rows r (R j) hj ((le_abs_self _).trans hk.le)).flip

theorem listLimit.weak (h : D.listLimit R r) :
    D.tends (fun j => law (R j)) (law r) := weak_limit h.1 fun i _ => h.2 i

theorem extract (s : Row E m) (h : D.tends (fun j => law (R j)) (law s)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r : Row E n, law r = law s ∧
      (∀ i, lim (fun j => wt (R (φ j)) i) (wt r i)) ∧
      (∀ i, wt r i ≠ 0 → D.atPoint (fun j => pos (R (φ j)) i) (pos r i)) ∧
      (∀ i, D.atPoint (fun j => D.moved (R (φ j)) (pos r) i) (pos r i)) := by
  obtain ⟨φ,hφ,p,hp⟩ := D.anchors s R
  obtain ⟨ψ,hψ,a,ha⟩ := vector_subseq (fun j => wt (R (φ j)))
    (fun j i => nn _ _) (fun j i => one _ _)
  let T := fun j => R (φ (ψ j))
  have hv : valid a := by
    refine ⟨fun i => (ha i).nonneg (fun j => nn _ _), ?_⟩
    have hh := lim.sum univ (fun j => wt (T j)) a ha
    simp only [norm] at hh
    exact hh.unique (lim.const 1)
  let q : Row E n := ⟨(p,a),hv⟩
  have ht : D.tends (fun j => law (T j)) (law s) := h.sub (hφ.comp hψ)
  have hp' : ∀ j i k, D.d (pos (T j) i) (p i) ≤ D.d (pos (T j) i) (pos s k) :=
    fun j => hp (ψ j)
  have hq : ∀ i, wt q i ≠ 0 → D.atPoint (fun j => pos (T j) i) (pos q i) := by
    intro i hi e he
    have hi' : 0 < a i := lt_of_le_of_ne (nn q i) (Ne.symm hi)
    filter_upwards [(ha i).above (half_lt_self hi'),localize ht hp' i (half_pos hi') he]
      with j hw hj
    exact hj (hw.le.trans ((wt_le_atom (T j) i).trans (D.atom_score (T j) _)))
  refine ⟨φ ∘ ψ,hφ.comp hψ,q,?_,ha,hq,moved_limit ht hp'⟩
  exact tends.unique q s (weak_limit (r:=q) (R:=T) ha hq) ht

theorem factor_limit (h : D.tends (fun j => law (R j)) (law r)) (i : Fin n)
    (hw : lim (fun j => wt (R j) i) (wt r i)) (hi : 0 < wt r i)
    (hp : D.atPoint (fun j => pos (R j) i) (pos r i)) :
    lim (fun j => D.factor n (law (R j)) (pos (R j) i))
      (D.factor n (law r) (pos r i)) := by
  intro a ha
  let b := wt r i / 2
  have hb : 0 < b := half_pos hi
  let e := a * b / 4
  have he : 0 < e := div_pos (mul_pos ha hb) (by norm_num)
  filter_upwards [h e he,hp e he,hw.above (half_lt_self hi)] with j hj hx hw'
  have h1 := stability (R j) r he hj.1 (x := pos (R j) i) hb
    ((half_lt_self hi).le.trans (wt_le_atom r i))
  have h2 := stability r (R j) he hj.2 (x := pos r i) hb
    (hw'.le.trans (wt_le_atom (R j) i))
  rw [D.sym (pos r i)] at h2
  have h3 : (D.d (pos (R j) i) (pos r i) + 2 * e) / b < a := by
    apply (div_lt_iff₀ hb).mpr
    change D.d (pos (R j) i) (pos r i) < e at hx
    unfold e at *
    linarith
  unfold factor
  rw [abs_lt]
  simp only [max_def]
  split <;> split <;> constructor <;> linarith

theorem raw_limit (h : D.tends (fun j => law (R j)) (law r)) (i : Fin n)
    (hw : lim (fun j => wt (R j) i) (wt r i))
    (hp : wt r i ≠ 0 → D.atPoint (fun j => pos (R j) i) (pos r i)) :
    lim (fun j => raw (R j) (D.factor n (law (R j))) i)
      (raw r (D.factor n (law r)) i) := by
  by_cases hi : wt r i = 0
  · intro a ha
    filter_upwards [hw a ha] with j hj
    simp only [raw,hi,zero_mul,sub_zero] at *
    rw [abs_of_nonneg (mul_nonneg (nn _ _) (D.factor_nn _ _ _))]
    exact (mul_le_of_le_one_right (nn _ _) (D.factor_one _ _)).trans_lt
      ((le_abs_self _).trans_lt hj)
  · exact hw.prod01 (factor_limit h i hw (lt_of_le_of_ne (nn r i) (Ne.symm hi)) (hp hi))
      (by rw [abs_of_nonneg (nn r i)]; exact one r i)
      (fun j => by rw [abs_of_nonneg (D.factor_nn _ _ _)]; exact D.factor_one _ _)
end KW.Geo
end
end

/- KWReg.lean -/
section
noncomputable section
open scoped Classical
open Filter Finset Topology
namespace KW.Geo
universe u
variable {E : Type u} {n m : ℕ} (D : Geo E)
def denomVal (r : Row E n) := law r (D.factor n (law r))
def newWt (r : Row E n) (i : Fin n) :=
  (D.denomVal r)⁻¹ * raw r (D.factor n (law r)) i
theorem valid_new (r : Row E n) : valid (D.newWt r) := by
  constructor
  · exact fun i => mul_nonneg (inv_nonneg.mpr (D.denom_pos r).le)
      (mul_nonneg (nn r i) (D.factor_nn n _ _))
  · unfold newWt
    rw [← mul_sum]
    exact inv_mul_cancel₀ (D.denom_pos r).ne'

/-- Replace a discarded position by its anchor, leaving the law unchanged. -/
def output (r : Row E n) (p : Fin n → E) : Row E n :=
  ⟨(D.moved r p,D.newWt r),D.valid_new r⟩
theorem output_law (r : Row E n) (p : Fin n → E) :
    law (D.output r p) = D.reg n (law r) := by
  funext g
  change ∑ i, D.newWt r i * g (D.moved r p i) =
    (D.denomVal r)⁻¹ * ∑ i, wt r i * (D.factor n (law r) (pos r i) * g (pos r i))
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : D.factor n (law r) (pos r i) = 0
  · simp [newWt,raw,hi]
  · simp [newWt,raw,moved,hi,mul_assoc]
theorem output_abs (r : Row E n) (i : Fin n) : |D.newWt r i| ≤ 1 := by
  change |wt (D.output r (pos r)) i| ≤ 1
  rw [abs_of_nonneg (nn _ _)]
  exact one _ _

variable {D}
theorem reg_lift (s : Row E m) {R : ℕ → Row E n}
    (h : D.tends (fun j => law (R j)) (law s)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r : Row E n, ∃ T : ℕ → Row E n,
    law r = D.reg n (law s) ∧ (∀ j, law (T j) = D.reg n (law (R (φ j)))) ∧
      D.listLimit T r := by
  obtain ⟨φ,hφ,r,he,hw,hx,hm⟩ := extract s h
  let U := fun j => R (φ j)
  have ht : D.tends (fun j => law (U j)) (law r) := by rw [he]; exact h.sub hφ
  have hr := fun i => raw_limit ht i (hw i) (hx i)
  have hz : lim (fun j => D.denomVal (U j)) (D.denomVal r) :=
    lim.sum univ (fun j => raw (U j) (D.factor n (law (U j))))
      (raw r (D.factor n (law r))) hr
  refine ⟨φ,hφ,D.output r (pos r),fun j => D.output (U j) (pos r),?_,
    fun j => D.output_law _ _,?_,?_⟩
  · rw [D.output_law,he]
  · intro i
    exact (hr i).normalized hz (cut_pos (count_pos r)) (fun j => D.denom _)
      (D.denom_pos r) (D.output_abs r i)
  · intro i
    have heq : pos (D.output r (pos r)) i = pos r i := by
      change D.moved r (pos r) i = pos r i
      simp [moved]
    rw [heq]
    exact hm i

/-- Final topology of every list length. The finite products of metric
    position spaces and the simplex are first countable. -/
def qOpen (D : Geo E) (V : Set (Law E)) : Prop :=
  ∀ (m : ℕ) (r : Row E m) (R : ℕ → Row E m),
    D.listLimit R r → law r ∈ V → ∀ᶠ j in atTop, law (R j) ∈ V

theorem reg_local {μ : Law E} (hμ : cap n μ) {V : Set (Law E)} (hV : D.qOpen V)
    (hm : D.reg n μ ∈ V) :
    ∃ e : ℝ, 0 < e ∧ ∀ ν, cap n ν → D.near ν μ e → D.reg n ν ∈ V := by
  obtain ⟨s,rfl⟩ := hμ
  by_contra! h
  have bad : ∀ j : ℕ, ∃ r : Row E n, D.near (law r) (law s) (rad j) ∧
      D.reg n (law r) ∉ V := by
    intro j
    obtain ⟨ν,⟨r,rfl⟩,hn,hb⟩ := h _ (rad_pos j)
    exact ⟨r,hn,hb⟩
  choose R hR hb using bad
  have ht : D.tends (fun j => law (R j)) (law s) := by
    intro e he
    filter_upwards [rad_small he] with j hj
    exact (hR j).mono hj.le
  obtain ⟨φ,_,r,T,hr,hT,hl⟩ := reg_lift s ht
  obtain ⟨j,hj⟩ := (hV _ r T hl (by rwa [hr])).exists
  rw [hT] at hj
  exact hb _ hj

def lpBall (D : Geo E) (μ : Law E) (e : ℝ) : Set (Law E) :=
  {ν | ∃ a : ℝ, 0 < a ∧ a < e ∧ D.near ν μ a}
theorem qOpen_lpBall (D : Geo E) (μ : Law E) (e : ℝ) : D.qOpen (D.lpBall μ e) := by
  intro m r R hr hv
  obtain ⟨a,ha,hae,hnear⟩ := hv
  filter_upwards [hr.weak _ (half_pos (sub_pos.mpr hae))] with j hj
  exact ⟨(e-a)/2 + a, by linarith, by linarith, hj.trans hnear⟩
end KW.Geo
end
end

/- KWSection.lean -/
section
/-! The ambient carrier includes irrelevant functionals. All invariants
    require a representative at their stage. Outside finite laws the two
    topologies give the extra points the discrete disjoint-summand topology. -/
noncomputable section
open scoped Classical
open Filter Finset Topology
namespace KW
universe u v
variable {E : Type u} {B : Type v} {n m : ℕ}
def finiteLaw (μ : Law E) := ∃ n, cap n μ
namespace Geo
variable (D : Geo E)

@[instance_reducible] def quotientTop : TopologicalSpace (Law E) where
  IsOpen := D.qOpen
  isOpen_univ := fun _ _ _ _ _ => Eventually.of_forall fun _ => Set.mem_univ _
  isOpen_inter := fun _ _ hs ht n r R h hr =>
    (hs n r R h hr.1).and (ht n r R h hr.2)
  isOpen_sUnion := by
    intro S hS n r R h hr
    obtain ⟨V,hV,hrV⟩ := Set.mem_sUnion.mp hr
    filter_upwards [hS V hV n r R h hrV] with j hj
    exact Set.mem_sUnion.mpr ⟨V,hV,hj⟩

def lpOpen (V : Set (Law E)) : Prop :=
  ∀ μ, finiteLaw μ → μ ∈ V → ∃ e : ℝ, 0 < e ∧
    ∀ ν, finiteLaw ν → D.near ν μ e → ν ∈ V

@[instance_reducible] def lpTop : TopologicalSpace (Law E) where
  IsOpen := D.lpOpen
  isOpen_univ := fun _ _ _ => ⟨1,one_pos,fun _ _ _ => Set.mem_univ _⟩
  isOpen_inter := by
    intro s t hs ht μ hμ hm
    obtain ⟨e,he,H⟩ := hs μ hμ hm.1
    obtain ⟨f,hf,K⟩ := ht μ hμ hm.2
    exact ⟨min e f,lt_min he hf,fun ν hv h =>
      ⟨H ν hv (h.mono (min_le_left _ _)), K ν hv (h.mono (min_le_right _ _))⟩⟩
  isOpen_sUnion := by
    intro S hS μ hf h
    obtain ⟨V,hV,hrV⟩ := Set.mem_sUnion.mp h
    obtain ⟨e,he,H⟩ := hS V hV μ hf hrV
    exact ⟨e,he,fun ν hv hν => Set.mem_sUnion.mpr ⟨V,hV,H ν hv hν⟩⟩

theorem id_cont : @Continuous (Law E) (Law E) D.quotientTop D.lpTop id := by
  refine @Continuous.mk _ _ D.quotientTop D.lpTop id ?_
  intro V hV
  change D.lpOpen V at hV
  change D.qOpen V
  intro n r R h hr
  obtain ⟨e,he,H⟩ := hV (law r) ⟨n,r,rfl⟩ hr
  filter_upwards [h.weak e he] with j hj
  exact H _ ⟨n,R j,rfl⟩ hj

theorem open_ball (μ : Law E) (e : ℝ) : D.lpOpen (D.lpBall μ e) := by
  rintro ν _ ⟨a,ha,hae,h⟩
  refine ⟨(e-a)/2,half_pos (sub_pos.mpr hae),?_⟩
  intro τ _ k
  exact ⟨(e-a)/2 + a,by linarith,by linarith,k.trans h⟩

theorem reg_cont [TopologicalSpace B] {f : B → Law E}
    (h : @Continuous B (Law E) _ D.lpTop f) (hf : ∀ b, cap n (f b)) :
    @Continuous B (Law E) _ D.quotientTop (fun b => D.reg n (f b)) := by
  refine @Continuous.mk _ _ _ D.quotientTop (fun b => D.reg n (f b)) ?_
  intro V hV
  change D.qOpen V at hV
  apply isOpen_iff_mem_nhds.mpr
  intro b hb
  obtain ⟨e,he,H⟩ := reg_local (D:=D) (hf b) hV hb
  have ho := @Continuous.isOpen_preimage _ _ _ D.lpTop f h (D.lpBall (f b) e) (D.open_ball (f b) e)
  have hx : b ∈ f ⁻¹' D.lpBall (f b) e := by
    obtain ⟨r,hr⟩ := hf b
    refine ⟨e/2,half_pos he,half_lt_self he,?_⟩
    rw [← hr]
    exact D.self_near _ (half_pos he)
  apply mem_of_superset (ho.mem_nhds hx)
  rintro b' ⟨a,_,ha,k⟩
  exact H _ (hf b') (k.mono ha.le)

theorem mass_one (r : Row E n) (A : Set E) : mass (law r) A ≤ 1 := by
  rw [mass_eq, ← norm r]
  exact sum_le_sum fun i _ => by split <;> simp [nn]
theorem near_one (r : Row E n) (s : Row E m) : D.near (law r) (law s) 1 := by
  constructor
  · intro A B _
    linarith [mass_one r A,mass_nn s B]
  · intro A B _
    linarith [mass_one s A,mass_nn r B]

/-- Standard LP infimum in finite-set tests. -/
def lpDist (μ ν : Law E) := sInf {a : ℝ | 0 < a ∧
  ∀ A : Set E, A.Finite → mass μ A ≤ mass ν (D.grow A a) + a ∧
    mass ν A ≤ mass μ (D.grow A a) + a}
theorem lpDist_lt (r : Row E n) (s : Row E m) (e : ℝ) :
    D.lpDist (law r) (law s) < e ↔ law r ∈ D.lpBall (law s) e := by
  have hset : {a : ℝ | 0 < a ∧ ∀ A : Set E, A.Finite →
      mass (law r) A ≤ mass (law s) (D.grow A a) + a ∧
      mass (law s) A ≤ mass (law r) (D.grow A a) + a} =
      {a : ℝ | 0 < a ∧ D.near (law r) (law s) a} := by
    apply Set.ext
    intro a
    simp only [Set.mem_ofPred_eq,near,D.side_iff_finite]
    exact and_congr_right fun _ =>
      ⟨fun h => ⟨fun A ha => (h A ha).1,fun A ha => (h A ha).2⟩,
        fun h A ha => ⟨h.1 A ha,h.2 A ha⟩⟩
  unfold lpDist
  rw [hset]
  constructor
  · intro h
    obtain ⟨a,⟨ha,hk⟩,he⟩ := exists_lt_of_csInf_lt (s:={a : ℝ | 0 < a ∧ D.near (law r) (law s) a}) ⟨1,one_pos,D.near_one r s⟩ h
    exact ⟨a,ha,he,hk⟩
  · rintro ⟨a,ha,he,hk⟩
    exact lt_of_le_of_lt (csInf_le ⟨0,fun _ h => h.1.le⟩ ⟨ha,hk⟩) he

theorem lp_open_iff (V : Set (Law E)) : D.lpTop.IsOpen V ↔
    ∀ μ, finiteLaw μ → μ ∈ V → ∃ e : ℝ, 0 < e ∧
      ∀ ν, finiteLaw ν → D.lpDist ν μ < e → ν ∈ V := by
  constructor
  · rintro h μ ⟨m,s,rfl⟩ hs
    obtain ⟨e,he,H⟩ := h _ ⟨m,s,rfl⟩ hs
    refine ⟨e,he,?_⟩
    rintro ν ⟨n,r,rfl⟩ hn
    obtain ⟨_,_,ha,hk⟩ := (D.lpDist_lt r s e).mp hn
    exact H _ ⟨n,r,rfl⟩ (hk.mono ha.le)
  · rintro h μ ⟨m,s,rfl⟩ hs
    obtain ⟨e,he,H⟩ := h _ ⟨m,s,rfl⟩ hs
    refine ⟨e/2,half_pos he,?_⟩
    rintro ν ⟨n,r,rfl⟩ hn
    exact H _ ⟨n,r,rfl⟩ ((D.lpDist_lt r s e).mpr ⟨_,half_pos he,half_lt_self he,hn⟩)
end Geo

variable [TopologicalSpace B]
def solves (T : TopologicalSpace (Law E)) (n : ℕ) (A : B → Set E) :=
  ∃ f : B → Law E, @Continuous B (Law E) _ T f ∧
    ∀ b, cap n (f b) ∧ supports (f b) (A b)
theorem transfer (D : Geo E) (A : B → Set E) (n : ℕ) :
    solves D.quotientTop n A ↔ solves D.lpTop n A := by
  constructor
  · rintro ⟨f,hf,h⟩
    refine ⟨f,?_,h⟩
    exact @Continuous.mk B _ _ D.lpTop f fun V hV =>
      @Continuous.isOpen_preimage _ _ _ D.quotientTop _ hf V
        (@Continuous.isOpen_preimage _ _ D.quotientTop D.lpTop _ D.id_cont V hV)
  · rintro ⟨f,hf,h⟩
    exact ⟨fun b => D.reg n (f b),D.reg_cont hf (fun b => (h b).1),
      fun b => ⟨D.reg_cap (h b).1,D.reg_support (h b).1 (h b).2⟩⟩

def least (P : ℕ → Prop) : Option ℕ :=
  if h : ∃ k, P k then some (Nat.find h) else none
def cost (T : TopologicalSpace (Law E)) (A : B → Set E) :=
  least fun k => solves T (k+1) A
def secat (T : TopologicalSpace (Law E)) (p : E → B) :=
  cost T fun b => {x | p x = b}
theorem cost_eq (D : Geo E) (A : B → Set E) :
    cost D.quotientTop A = cost D.lpTop A := by
  unfold cost
  exact congrArg least (funext fun k => propext (transfer D A (k+1)))
theorem section_eq (D : Geo E) (p : E → B) :
    secat D.quotientTop p = secat D.lpTop p :=
  cost_eq D _
end KW
end
end

/- KWBridge.lean -/
section
/-! Identification with ordinary metric list spaces and the LP distance.
    Tests can be any family including the finite subsets. -/
noncomputable section
open scoped Classical
open Filter Topology
namespace KW
universe u v
variable {E : Type u} {B : Type v} {n m : ℕ}

def metric (E : Type u) [MetricSpace E] : Geo E where
  d := dist
  self := dist_self
  sym := dist_comm
  tri := dist_triangle
  sep := fun _ _ h => dist_pos.mpr h

section Quotient
variable [MetricSpace E]
theorem list_iff (R : ℕ → Row E n) (r : Row E n) :
    (metric E).listLimit R r ↔ Tendsto R atTop (𝓝 r) := by
  rw [tendsto_subtype_rng,Prod.tendsto_iff,tendsto_pi_nhds,tendsto_pi_nhds]
  simp only [Geo.listLimit,Geo.atPoint,lim,pos,wt,metric,Metric.tendsto_nhds,Real.dist_eq]
  exact and_comm

theorem quotient_iff (V : Set (Law E)) :
    (metric E).quotientTop.IsOpen V ↔
      ∀ n : ℕ, IsOpen ((law : Row E n → Law E) ⁻¹' V) := by
  change (metric E).qOpen V ↔ _
  constructor
  · intro h n
    apply isClosed_compl_iff.mp
    apply IsSeqClosed.isClosed
    intro R r hR ht hr
    obtain ⟨j,hj⟩ := (h n r R ((list_iff R r).mpr ht) hr).exists
    exact hR j hj
  · intro h n r R ht hr
    exact ((list_iff R r).mp ht).eventually ((h n).mem_nhds hr)

abbrev FinLaw (E : Type u) := {μ : Law E // finiteLaw μ}
def pack (n : ℕ) (r : Row E n) : FinLaw E := ⟨law r, n, r, rfl⟩
@[instance_reducible] def onFinite (T : TopologicalSpace (Law E)) : TopologicalSpace (FinLaw E) :=
  TopologicalSpace.induced Subtype.val T

theorem finite_quotient_iff (V : Set (FinLaw E)) :
    (onFinite (metric E).quotientTop).IsOpen V ↔
      ∀ n : ℕ, IsOpen ((pack n) ⁻¹' V) := by
  constructor
  · rintro ⟨W,hW,rfl⟩ n
    exact (quotient_iff W).mp hW n
  · intro h
    let W := (Subtype.val : FinLaw E → Law E) '' V
    have eq : (Subtype.val : FinLaw E → Law E) ⁻¹' W = V :=
      Set.preimage_image_eq _ Subtype.val_injective
    refine ⟨W,(quotient_iff W).mpr ?_,eq⟩
    intro n
    have e : (law : Row E n → Law E) ⁻¹' W = pack n ⁻¹' V :=
      congrArg (fun A => pack n ⁻¹' A) eq
    rw [e]
    exact h n
end Quotient

namespace Geo
variable (D : Geo E)
def testedLP (test : Set E → Prop) (μ ν : Law E) := sInf {a : ℝ | 0 < a ∧
  ∀ A : Set E, test A → mass μ A ≤ mass ν (D.grow A a) + a ∧
    mass ν A ≤ mass μ (D.grow A a) + a}

theorem tested_eq (test : Set E → Prop) (ht : ∀ A : Set E, A.Finite → test A)
    (r : Row E n) (s : Row E m) :
    D.testedLP test (law r) (law s) = D.lpDist (law r) (law s) := by
  unfold testedLP lpDist
  apply congrArg sInf
  ext a
  constructor
  · exact fun h => ⟨h.1,fun A hA => h.2 A (ht A hA)⟩
  · intro h
    have h1 := (D.side_iff_finite r s a).mpr fun A ha => (h.2 A ha).1
    have h2 := (D.side_iff_finite s r a).mpr fun A ha => (h.2 A ha).2
    exact ⟨h.1,fun A _ =>
      ⟨h1 A _ fun x hx y hy => ⟨x,hx,hy⟩,h2 A _ fun x hx y hy => ⟨x,hx,hy⟩⟩⟩

abbrev Stage (E : Type u) (n : ℕ) := {μ : Law E // cap n μ}
@[instance_reducible] def stageTop (T : TopologicalSpace (Law E)) (n : ℕ) :
    TopologicalSpace (Stage E n) := TopologicalSpace.induced Subtype.val T

def regMap (n : ℕ) (μ : Stage E n) : Stage E n := ⟨D.reg n μ.val,D.reg_cap μ.property⟩

theorem regMap_cont (n : ℕ) :
    @Continuous _ _ (stageTop D.lpTop n) (stageTop D.quotientTop n) (D.regMap n) := by
  let _ : TopologicalSpace (Stage E n) := stageTop D.lpTop n
  have h : @Continuous _ _ (stageTop D.lpTop n) D.lpTop
      (Subtype.val : Stage E n → Law E) := by
    refine @Continuous.mk _ _ (stageTop D.lpTop n) D.lpTop _ ?_
    exact fun W hW => ⟨W,hW,rfl⟩
  have hc := D.reg_cont h fun μ => (μ.property : cap n μ.val)
  refine @Continuous.mk _ _ (stageTop D.lpTop n) (stageTop D.quotientTop n) _ ?_
  rintro V ⟨W,hW,rfl⟩
  exact @Continuous.isOpen_preimage _ _ (stageTop D.lpTop n) D.quotientTop _ hc W hW

theorem regMap_support (μ : Stage E n) (x : E) (hx : 0 < atom (D.regMap n μ).val x) :
    0 < atom μ.val x := by
  exact D.reg_support μ.property (A := {y | 0 < atom μ.val y}) (fun _ h => h) x hx
end Geo

theorem metric_section_eq [MetricSpace E] [TopologicalSpace B] (p : E → B) :
    secat (metric E).quotientTop p = secat (metric E).lpTop p :=
  section_eq _ _
end KW
end
end

/- KWCount.lean -/
section
/-! Counting distinct positive atoms, independently of list length. -/
noncomputable section
open scoped Classical
open Finset
namespace KW
universe u
variable {E : Type u} {n m : ℕ}

theorem cover_of_cap {μ : Law E} (h : cap n μ) :
    ∃ x : Fin n → E, supports μ (Set.range x) := by
  obtain ⟨r,rfl⟩ := h
  refine ⟨pos r,fun y hy => ?_⟩
  obtain ⟨i,hi,_⟩ := atom_index r hy
  exact ⟨i,hi⟩

theorem cap_of_cover (r : Row E m) (x : Fin n → E) (h : supports (law r) (Set.range x)) :
    cap n (law r) := by
  have hpos : ∃ i, 0 < wt r i := by
    by_contra! hn
    have hl := sum_nonpos (s:=univ) (f:=wt r) (fun i _ => hn i)
    rw [norm] at hl
    exact not_le.mpr one_pos hl
  obtain ⟨i0,h0⟩ := hpos
  obtain ⟨k0,_⟩ := h _ (h0.trans_le (wt_le_atom r i0))
  have hk : ∀ i, ∃ k, wt r i ≠ 0 → x k = pos r i := by
    intro i
    by_cases hi : wt r i = 0
    · exact ⟨k0,fun he => (he hi).elim⟩
    obtain ⟨k,hk⟩ := h _ ((lt_of_le_of_ne (nn r i) (Ne.symm hi)).trans_le
      (wt_le_atom r i))
    exact ⟨k,fun _ => hk⟩
  choose c hc using hk
  let w := fun k => ∑ i, if c i = k then wt r i else 0
  have hw : valid w := by
    constructor
    · exact fun k => sum_nonneg fun i _ => by split <;> simp [nn]
    · unfold w
      rw [sum_comm]
      simpa using norm r
  refine ⟨⟨(x,w),hw⟩,?_⟩
  funext g
  change ∑ k, w k * g (x k) = ∑ i, wt r i * g (pos r i)
  simp only [w,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : wt r i = 0
  · simp [hi]
  · simp [hc i hi]

theorem count_iff (μ : Law E) (n : ℕ) :
    cap n μ ↔ finiteLaw μ ∧ ∃ x : Fin n → E, supports μ (Set.range x) := by
  constructor
  · exact fun h => ⟨⟨n,h⟩,cover_of_cap h⟩
  · rintro ⟨⟨m,r,rfl⟩,x,hx⟩
    exact cap_of_cover r x hx
end KW
end
end

/- KWFiber.lean -/
section
/-! Comparison with literal sections of the single-fiber measure projection. -/
noncomputable section
open scoped Classical
namespace KW
universe u v
variable {E : Type u} {B : Type v} (p : E → B) (n : ℕ)
abbrev FiberLaws := {μ : Law E // cap n μ ∧ ∃ b : B, supports μ {x | p x = b}}
def projection (μ : FiberLaws p n) : B := Classical.choose μ.property.2
theorem projection_spec (μ : FiberLaws p n) :
    supports μ.val {x | p x = projection p n μ} := Classical.choose_spec μ.property.2

theorem has_atom (μ : Law E) (h : cap n μ) : ∃ x, 0 < atom μ x := by
  obtain ⟨r,rfl⟩ := h
  by_contra! hc
  have h₁ := Finset.sum_nonpos (s:=Finset.univ) (f:=wt r)
    (fun i _ => (wt_le_atom r i).trans (hc _))
  rw [norm] at h₁
  exact not_le.mpr one_pos h₁

theorem projection_unique (μ : FiberLaws p n) (b : B)
    (h : supports μ.val {x | p x = b}) : projection p n μ = b := by
  obtain ⟨x,hx⟩ := has_atom n μ.val μ.property.1
  have he : p x = projection p n μ := projection_spec p n μ x hx
  exact he.symm.trans (h x hx)

variable [TopologicalSpace B]
def hasSection (T : TopologicalSpace (Law E)) :=
  ∃ σ : B → FiberLaws p n,
    @Continuous _ _ _ (TopologicalSpace.induced Subtype.val T) σ ∧
      ∀ b, projection p n (σ b) = b

theorem section_iff (T : TopologicalSpace (Law E)) :
    hasSection p n T ↔ solves T n (fun b => {x | p x = b}) := by
  constructor
  · rintro ⟨σ,hσ,h⟩
    refine ⟨fun b => (σ b).val,?_,fun b => ⟨(σ b).property.1,?_⟩⟩
    · refine @Continuous.mk _ _ _ T _ ?_
      intro V hV
      exact @Continuous.isOpen_preimage _ _ _ (TopologicalSpace.induced Subtype.val T)
        σ hσ (Subtype.val ⁻¹' V) ⟨V,hV,rfl⟩
    · have hh := projection_spec p n (σ b)
      rw [h b] at hh
      exact hh
  · rintro ⟨f,hf,h⟩
    let σ : B → FiberLaws p n := fun b => ⟨f b,(h b).1,b,(h b).2⟩
    refine ⟨σ,?_,fun b => projection_unique p n (σ b) b (h b).2⟩
    refine @Continuous.mk _ _ _ (TopologicalSpace.induced Subtype.val T) σ ?_
    rintro V ⟨W,hW,rfl⟩
    exact @Continuous.isOpen_preimage _ _ _ T f hf W hW

theorem literal_sections [MetricSpace E] :
    hasSection p n (metric E).quotientTop ↔ hasSection p n (metric E).lpTop := by
  rw [section_iff,section_iff]
  exact transfer _ _ _
end KW

namespace KW
universe u v
variable {E : Type u} {B : Type v} [MetricSpace E] [TopologicalSpace B]
variable (p : E → B) (n : ℕ)
def hits (U : Set E) : Set (Law E) := {μ | ∃ x ∈ U, 0 < atom μ x}

theorem hits_open {U : Set E} (hU : IsOpen U) : (metric E).lpOpen (hits U) := by
  rintro μ _ ⟨x,hx,hμ⟩
  obtain ⟨a,ha,hu⟩ := Metric.isOpen_iff.mp hU x hx
  let e := min a (atom μ x / 2)
  have he : 0 < e := lt_min ha (half_pos hμ)
  refine ⟨e,he,?_⟩
  rintro ν ⟨m,r,rfl⟩ hn
  have ht : atom μ x ≤ mass (law r) U + e := by
    apply hn.2 {x} U
    intro y hy z hz
    rw [Set.mem_singleton_iff] at hy
    subst y
    apply hu
    rw [Metric.mem_ball, dist_comm]
    exact lt_of_lt_of_le hz (min_le_left _ _)
  have he' : e < atom μ x := (min_le_right _ _).trans_lt (half_lt_self hμ)
  have hm : 0 < mass (law r) U := by linarith
  by_contra h
  apply (not_le.mpr hm)
  rw [mass_eq]
  apply Finset.sum_nonpos
  intro i _
  split
  · next hi =>
      apply le_of_not_gt
      intro hpos
      exact h ⟨pos r i,hi,hpos.trans_le (wt_le_atom r i)⟩
  · exact le_rfl

theorem projection_cont (T : TopologicalSpace (Law E)) (hp : Continuous p)
    (ht : ∀ V, (metric E).lpOpen V → T.IsOpen V) :
    @Continuous _ _ (TopologicalSpace.induced Subtype.val T) _ (projection p n) := by
  refine @Continuous.mk _ _ (TopologicalSpace.induced Subtype.val T) _ _ ?_
  intro V hV
  refine ⟨hits (p ⁻¹' V),ht _ (hits_open (hV.preimage hp)),?_⟩
  apply Set.ext
  intro μ
  constructor
  · rintro ⟨x,hx,hpos⟩
    have he : p x = projection p n μ := projection_spec p n μ x hpos
    change projection p n μ ∈ V
    rwa [← he]
  · intro hb
    obtain ⟨x,hpos⟩ := has_atom n μ.val μ.property.1
    have he : p x = projection p n μ := projection_spec p n μ x hpos
    exact ⟨x,show p x ∈ V by rw [he]; exact hb,hpos⟩

theorem projections_continuous (hp : Continuous p) :
    @Continuous _ _ (TopologicalSpace.induced Subtype.val (metric E).quotientTop) _
      (projection p n) ∧
    @Continuous _ _ (TopologicalSpace.induced Subtype.val (metric E).lpTop) _
      (projection p n) := by
  exact ⟨projection_cont p n _ hp (fun V hV =>
    @Continuous.isOpen_preimage _ _ (metric E).quotientTop (metric E).lpTop _
      (metric E).id_cont V hV),projection_cont p n _ hp fun _ h => h⟩
end KW
end
end

/- KWMap.lean -/
section
/-! Functoriality needed for time reversal and for changing metric models. -/
noncomputable section
open scoped Classical
open Filter Topology
namespace KW
universe u v w
variable {E : Type u} {F : Type v} {B : Type w} {n : ℕ}

def push (g : E → F) (μ : Law E) : Law F := fun h => μ (h ∘ g)
def mapRow (g : E → F) (r : Row E n) : Row F n :=
  ⟨(g ∘ pos r,wt r),r.property⟩
theorem push_law (g : E → F) (r : Row E n) :
    push g (law r) = law (mapRow g r) := rfl

theorem push_supported (g : E → F) (r : Row E n) {A : Set E} {C : Set F}
    (h : supports (law r) A) (hg : ∀ x ∈ A, g x ∈ C) :
    supports (push g (law r)) C := by
  intro y hy
  obtain ⟨i,hi,hi'⟩ := atom_index (mapRow g r) hy
  rw [← hi]
  exact hg _ (h (pos r i) (lt_of_lt_of_le hi' (wt_le_atom r i)))

variable [MetricSpace E] [MetricSpace F] [TopologicalSpace B]
theorem push_cont (g : E → F) (hg : Continuous g) :
    @Continuous _ _ (metric E).quotientTop (metric F).quotientTop (push g) := by
  refine @Continuous.mk _ _ (metric E).quotientTop (metric F).quotientTop (push g) ?_
  intro V hV
  change (metric F).qOpen V at hV
  change (metric E).qOpen (push g ⁻¹' V)
  intro n r R h hr
  refine hV n (mapRow g r) (fun j => mapRow g (R j)) ⟨h.1,?_⟩ hr
  intro i
  have hx : Tendsto (fun j => pos (R j) i) atTop (𝓝 (pos r i)) :=
    Metric.tendsto_nhds.mpr (h.2 i)
  exact Metric.tendsto_nhds.mp ((hg.tendsto _).comp hx)

theorem map_solves (g : E → F) (hg : Continuous g) {A : B → Set E} {C : B → Set F}
    (h : ∀ b x, x ∈ A b → g x ∈ C b) :
    solves (metric E).quotientTop n A → solves (metric F).quotientTop n C := by
  rintro ⟨f,hf,H⟩
  refine ⟨fun b => push g (f b),?_,?_⟩
  · refine @Continuous.mk _ _ _ (metric F).quotientTop _ ?_
    intro V hV
    exact @Continuous.isOpen_preimage _ _ _ (metric E).quotientTop f hf _
      (@Continuous.isOpen_preimage _ _ (metric E).quotientTop (metric F).quotientTop _
        (push_cont g hg) V hV)
  · intro b
    obtain ⟨⟨r,hr⟩,hA⟩ := H b
    dsimp only
    rw [← hr] at hA ⊢
    exact ⟨⟨mapRow g r,rfl⟩,push_supported g r hA (h b)⟩

theorem change_candidates (g : E → F) (k : F → E) (hg : Continuous g) (hk : Continuous k)
    {A : B → Set E} {C : B → Set F} (h : ∀ b x, x ∈ A b → g x ∈ C b)
    (h' : ∀ b y, y ∈ C b → k y ∈ A b) :
    cost (metric E).quotientTop A = cost (metric F).lpTop C := by
  rw [← cost_eq (metric F)]
  unfold cost
  exact congrArg least (funext fun _ => propext
    ⟨map_solves g hg h,map_solves k hk h'⟩)
end KW
end
end

/- KWRestrict.lean -/
section
/-! Shrinking the ambient candidate space on the LP side. -/
noncomputable section
open scoped Classical
open Filter Topology
namespace KW
universe u v w
variable {E : Type u} {F : Type v} {B : Type w} {n m : ℕ}

theorem mass_agree_on {K A C : Set E} (r : Row E n) (hr : supports (law r) K)
    (h : ∀ x ∈ K, x ∈ A → x ∈ C) : mass (law r) A ≤ mass (law r) C := by
  rw [mass_eq,mass_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : wt r i = 0
  · simp [hi]
  have hk := hr (pos r i) ((lt_of_le_of_ne (nn r i) (Ne.symm hi)).trans_le (wt_le_atom r i))
  by_cases ha : pos r i ∈ A
  · simp [ha,h _ hk ha]
  · simp only [ite_eq_right ha]
    split <;> simp [nn]

theorem mass_push (g : E → F) (μ : Law E) (A : Set F) :
    mass (push g μ) A = mass μ (g ⁻¹' A) := by
  unfold mass push
  congr 1

variable [MetricSpace E] [MetricSpace F] [TopologicalSpace B]
theorem side_push {K : Set E} (g : E → F)
    (hg : ∀ x ∈ K, ∀ y ∈ K, dist (g x) (g y) ≤ dist x y)
    (r : Row E n) (s : Row E m) (hr : supports (law r) K) (hs : supports (law s) K)
    {e : ℝ} (h : (metric E).side (law r) (law s) e) :
    (metric F).side (push g (law r)) (push g (law s)) e := by
  intro A C hac
  rw [mass_push,mass_push]
  let A' := K ∩ (g ⁻¹' A)
  let C' := {y | y ∈ K → g y ∈ C}
  have h1 := mass_agree_on (A:=g ⁻¹' A) (C:=A') r hr fun x hx ha => ⟨hx,ha⟩
  have h2 := mass_agree_on (A:=C') (C:=g ⁻¹' C) s hs fun y hy hc => hc hy
  have h3 := h A' C' fun x hx y hd hy =>
    hac (g x) hx.2 (g y) ((hg x hx.1 y hy).trans_lt hd)
  exact h1.trans (h3.trans (add_le_add_left h2 e))

theorem map_lp {K : Set E} (g : E → F)
    (hg : ∀ x ∈ K, ∀ y ∈ K, dist (g x) (g y) ≤ dist x y)
    {A : B → Set E} {C : B → Set F} (hs : ∀ b, A b ⊆ K)
    (h : ∀ b x, x ∈ A b → g x ∈ C b) :
    solves (metric E).lpTop n A → solves (metric F).lpTop n C := by
  rintro ⟨f,hf,H⟩
  have hK : ∀ b, supports (f b) K := fun b x hx => hs b ((H b).2 x hx)
  have hp : ∀ b, cap n (push g (f b)) ∧ supports (push g (f b)) (C b) := by
    intro b
    obtain ⟨⟨r,hr⟩,hA⟩ := H b
    rw [← hr] at hA ⊢
    exact ⟨⟨mapRow g r,rfl⟩,push_supported g r hA (h b)⟩
  refine ⟨fun b => push g (f b),?_,hp⟩
  refine @Continuous.mk _ _ _ (metric F).lpTop _ ?_
  intro V hV
  change (metric F).lpOpen V at hV
  apply isOpen_iff_mem_nhds.mpr
  intro b hb
  obtain ⟨e,he,G⟩ := hV _ ⟨n,(hp b).1⟩ hb
  have ho := @Continuous.isOpen_preimage _ _ _ (metric E).lpTop f hf _
    ((metric E).open_ball (f b) e)
  have hx : b ∈ f ⁻¹' (metric E).lpBall (f b) e := by
    obtain ⟨r,hr⟩ := (H b).1
    refine ⟨e/2,half_pos he,half_lt_self he,?_⟩
    rw [← hr]
    exact (metric E).self_near _ (half_pos he)
  apply mem_of_superset (ho.mem_nhds hx)
  rintro b' ⟨a,_,ha,k⟩
  apply G _ ⟨n,(hp b').1⟩
  obtain ⟨r,hr⟩ := (H b').1
  obtain ⟨s,ht⟩ := (H b).1
  have kr := hK b'
  have ks := hK b
  rw [←hr] at kr
  rw [←ht] at ks
  rw [←hr,←ht] at k ⊢
  exact ⟨side_push g hg r s kr ks (k.mono ha.le).1,
    side_push g hg s r ks kr (k.mono ha.le).2⟩

theorem restrict_lp (K : Set E) (z : K) (A : B → Set E) (hs : ∀ b, A b ⊆ K) :
    cost (metric (↥K)).lpTop (fun b => {x : K | x.val ∈ A b}) =
    cost (metric E).lpTop A := by
  unfold cost
  refine congrArg least (funext fun k => propext ⟨?_,?_⟩)
  · exact map_lp (K:=Set.univ) Subtype.val (fun _ _ _ _ => le_rfl)
      (fun _ => Set.subset_univ _) (fun _ _ hx => hx)
  · let g : E → K := fun x => if h : x ∈ K then ⟨x,h⟩ else z
    have eg : ∀ x, x ∈ K → (g x).val = x := fun x hx => by simp [g,hx]
    refine map_lp g ?_ hs ?_
    · intro x hx y hy
      change dist (g x).val (g y).val ≤ dist x y
      rw [eg x hx,eg y hy]
    · intro b x hx
      change (g x).val ∈ A b
      rwa [eg x (hs b hx)]
end KW
end
end

/- KWInterval.lean -/
section
noncomputable section
open scoped Classical
namespace KW
universe u
abbrev I := Set.Icc (0:ℝ) 1
def t0 : I := ⟨0,le_rfl,zero_le_one⟩
def t1 : I := ⟨1,zero_le_one,le_rfl⟩
def backwards : C(I,I) where
  toFun t := ⟨1-t.val,sub_nonneg.mpr t.property.2,sub_le_self _ t.property.1⟩
  continuous_toFun := (continuous_const.sub continuous_subtypeVal).subtype_mk _
theorem back0 : backwards t0 = t1 := Subtype.ext (sub_zero 1)
theorem back1 : backwards t1 = t0 := Subtype.ext (sub_self 1)
def time {r : ℕ} (hr : 2 ≤ r) (i : Fin r) : I :=
  ⟨(i.val:ℝ) / ((r-1:ℕ):ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr (show 0 < r-1 by omega))).mpr
      (Nat.cast_le.mpr (show i.val ≤ r-1 by omega))⟩

variable {X : Type u} [TopologicalSpace X]
abbrev Paths (X : Type u) [TopologicalSpace X] := C(I,X)
def based (x : X) : Set (Paths X) := {γ | γ t0 = x}
def ending (x : X) : Set (Paths X) := {γ | γ t1 = x}
def startToEnd (x : X) (γ : ↥(based x)) : ↥(ending x) :=
  ⟨γ.val.comp backwards, by
    change γ.val (backwards t1) = x
    rw [back1]; exact γ.property⟩
def endToStart (x : X) (γ : ↥(ending x)) : ↥(based x) :=
  ⟨γ.val.comp backwards, by
    change γ.val (backwards t0) = x
    rw [back0]; exact γ.property⟩
theorem start_cont (x : X) : Continuous (startToEnd x) :=
  ((ContinuousMap.continuous_precomp backwards).comp continuous_subtypeVal).subtype_mk _
theorem end_cont (x : X) : Continuous (endToStart x) :=
  ((ContinuousMap.continuous_precomp backwards).comp continuous_subtypeVal).subtype_mk _

def readPoints (X : Type u) [TopologicalSpace X] {r : ℕ} (hr : 2 ≤ r) :
    Paths X → Fin r → X := fun γ i => γ (time hr i)
theorem read_cont (X : Type u) [TopologicalSpace X] {r : ℕ} (hr : 2 ≤ r) :
    Continuous (readPoints X hr) := continuous_pi fun i => continuous_eval_const (time hr i)
theorem endpoint_cont (x : X) : Continuous (fun γ : ↥(based x) => γ.val t1) :=
  (continuous_eval_const t1 (F := Paths X)).comp continuous_subtypeVal
end KW
end
end

/- KWPaths.lean -/
section
/-! Path-space instances of the comparison. The left side of category
    uses paths starting at the basepoint. The right side uses laws on
    unrestricted paths with both endpoints prescribed in reverse order. -/
noncomputable section
open scoped Classical
namespace KW
universe u
variable {X : Type u} [MetricSpace X]
def acat (x : X) : Option ℕ :=
  secat (metric (↥(based x))).quotientTop (fun γ : ↥(based x) => γ.val t1)
def dcat (x : X) : Option ℕ :=
  cost (metric (Paths X)).lpTop (fun b : X => {γ : Paths X | γ t0 = b ∧ γ t1 = x})

theorem category (x : X) : acat x = dcat x := by
  let A := fun b : X => {γ : ↥(based x) | γ.val t1 = b}
  let C := fun b : X => {γ : Paths X | γ t0 = b ∧ γ t1 = x}
  let T := fun b : X => {γ : ↥(ending x) | γ.val ∈ C b}
  have h₁ : ∀ b γ, γ ∈ A b → startToEnd x γ ∈ T b := by
    intro b γ h
    change γ.val (backwards t0) = b ∧ γ.val (backwards t1) = x
    rw [back0,back1]
    exact ⟨h,γ.property⟩
  have h₂ : ∀ b γ, γ ∈ T b → endToStart x γ ∈ A b := by
    intro b γ h
    change γ.val (backwards t1) = b
    rw [back1]
    exact h.1
  have h₃ : ∀ b, C b ⊆ ending x := fun _ _ h => h.2
  let z : ↥(ending x) := ⟨ContinuousMap.const I x,rfl⟩
  exact (change_candidates _ _ (start_cont x) (end_cont x) h₁ h₂).trans
    (restrict_lp (ending x) z C h₃)

def ATC (X : Type u) [MetricSpace X] {r : ℕ} (hr : 2 ≤ r) : Option ℕ :=
  secat (metric (Paths X)).quotientTop (readPoints X hr)
def dTC (X : Type u) [MetricSpace X] {r : ℕ} (hr : 2 ≤ r) : Option ℕ :=
  secat (metric (Paths X)).lpTop (readPoints X hr)

theorem sequential (X : Type u) [MetricSpace X] {r : ℕ} (hr : 2 ≤ r) :
    ATC X hr = dTC X hr := metric_section_eq _
theorem ordinary (X : Type u) [MetricSpace X] : ATC X (le_refl 2) = dTC X (le_refl 2) :=
  sequential X _

/-- The category equality for each basepoint, and the sequential equality
    for every integer r at least two. No finiteness assumption on the cost. -/
theorem knudsen_weinberger (X : Type u) [MetricSpace X] :
    (∀ x : X, acat x = dcat x) ∧ (∀ r : ℕ, ∀ hr : 2 ≤ r, ATC X hr = dTC X hr) :=
  ⟨category, fun _ hr => sequential X hr⟩
end KW

namespace KW
universe u
theorem metrizable_version (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] :
    let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    (∀ x : X, acat x = dcat x) ∧ (∀ r : ℕ, ∀ hr : 2 ≤ r, ATC X hr = dTC X hr) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact knudsen_weinberger X
end KW
end
end

/- KWAudit.lean -/
section
#print KW.acat
#print KW.dcat
#print KW.ATC
#print KW.dTC
#print KW.time
#print KW.least
#print KW.solves
#print KW.Geo.lpDist
#print KW.Geo.score
#print KW.Geo.reg
#check KW.metrizable_version
#check KW.knudsen_weinberger
#check KW.metric_section_eq
#check KW.transfer
#check KW.Geo.regMap_cont
#check KW.Geo.regMap_support
#check KW.finite_quotient_iff
#check KW.Geo.tested_eq
#check KW.Geo.lp_open_iff
#check KW.count_iff
#print axioms KW.sharp_bound
#print axioms KW.count_iff
#print axioms KW.ext_law
#print axioms KW.Geo.stability
#print axioms KW.Geo.no_escape
#print axioms KW.Geo.denom
#print axioms KW.Geo.reg_lift
#print axioms KW.Geo.regMap_cont
#print axioms KW.Geo.regMap_support
#print axioms KW.finite_quotient_iff
#print axioms KW.Geo.tested_eq
#print axioms KW.Geo.lp_open_iff
#print axioms KW.transfer
#print axioms KW.cost_eq
#print axioms KW.metric_section_eq
#print axioms KW.restrict_lp
#print axioms KW.start_cont
#print axioms KW.end_cont
#print axioms KW.category
#print axioms KW.ordinary
#print axioms KW.sequential
#print axioms KW.knudsen_weinberger
#print axioms KW.metrizable_version
#print axioms KW.literal_sections
#print axioms KW.projections_continuous
end

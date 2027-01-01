module
public import Ports
@[expose] public section

/-! Adapted from the block solver for the enlarged set of generators. -/
open Finset
namespace HomotopyTypes.Blocks.Setup
variable {V : Type} [LinearOrder V] [Fintype V] [OrderBot V] {s k N : ℕ} {A : Type} [LinearOrder A]
  {ι : Type} {D : Setup V s k N A ι}
variable {J : Set ι}
section Solutions
variable {H : Type} [AddCommGroup H] {g : Finset V → H}

omit [Fintype V] in
/-- Every solution of the relations is determined by one value for each order. -/
theorem solve_switched (hg : Satisfies (D.switched J) D.relations g) (i : ι) :
    ∃ ζ : H, D.orderAt J i • ζ = 0 ∧ ∀ t x y, D.wideAt i t x y → D.F.pair g (D.S i t) (D.b i t x) (D.b i t y) =
      (D.signAt i t * coef (D.c i t) (D.d i t) (D.θ i t) (D.X i t) x y) • ζ := by
  have hw : Satisfies D.wide D.relations g := ⟨fun q h => hg.1 q (fun hq => h (D.support_wide J hq)), hg.2⟩
  have h1 : ∀ M x, g (D.F.face M {x}) = 0 := fun M x => wide_vanish hw.1 M _ (by simp)
  have htri : ∀ t < D.ℓ i, ∀ x y z, Tri (D.c i t) (D.d i t) (D.θ i t) (t = 0) x y z →
      D.F.pair g (D.S i t) (D.b i t x) (D.b i t y) + D.F.pair g (D.S i t) (D.b i t y) (D.b i t z) + D.F.pair g (D.S i t) (D.b i t z) (D.b i t x) = 0 := by
    intro t ht x y z h
    obtain ⟨n1, n2, n3⟩ := h.ne (c_ne_d ht)
    rw [← D.F.facetSum_tri g (fun M w hwc => wide_vanish hw.1 M w (by omega)) (b_ne n1) (b_ne n2) (b_ne n3)]
    exact hg.2 _ (Or.inl ⟨i, t, x, y, z, ht, h, rfl⟩)
  have hdead : ∀ t < D.ℓ i, ∀ x y,
      ¬ Live (D.c i t) (D.d i t) (D.θ i t) False x y →
      ¬ Live (D.c i t) (D.d i t) (D.θ i t) False y x →
      D.F.pair g (D.S i t) (D.b i t x) (D.b i t y) = 0 :=
    fun t ht x y a b => wide_dead hw.1 ht (fun h => a h.2) (fun h => b h.2)
  let ζ := D.F.pair g (D.S i 0) (D.b i 0 .a) (D.b i 0 (.col (D.c i 0)))
  have loc := fun t (ht : t < D.ℓ i) => solve_local (H := H) (e := D.signAt i t) (X := D.X i t)
    (D.digit i t ht) (c_ne_d ht) (fun x y => D.F.pair g (D.S i t) (D.b i t x) (D.b i t y)) (fun x y => D.F.pair_symm g (h1 _) _ _)
    (hdead t ht) (htri t ht) (ζ := ζ)
  have main : ∀ t < D.ℓ i, D.F.pair g (D.S i t) (D.b i t .a) (D.b i t (.col (D.c i t))) = D.signAt i t • ζ ∧
      D.F.pair g (D.S i t) (D.b i t .b) (D.b i t (.col (D.c i t))) = (D.signAt i t * D.X i t) • ζ := by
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
          D.phase i t • D.F.pair g (D.S i t) (D.b i t x) (D.b i t (.col (D.d i t))) := by
        intro x hx
        have h := ((transit_spec ht hx).2.2 H g hw.1).mp (hg.2 _ (Or.inr ⟨i, t, x, ht, hx, rfl⟩))
        unfold Frame.pair
        rw [ite_eq_left (b_lt.mpr (ab_lt hx _)), ite_eq_left (b_lt.mpr (ab_lt hx _)), h]
      rw [c_succ, tr _ (Or.inl rfl), tr _ (Or.inr rfl), l2,
        l1 .a (.col (D.d i t)) (by simp [Live]), smul_smul, smul_smul]
      constructor
      · congr 1
        simp [coef, half, signAt]
      · congr 1
        have : 2 * D.X i t - (2 * D.X i t - D.X i (t + 1)) = D.X i (t + 1) := by ring
        rw [this, ← mul_assoc]; rfl
  refine ⟨ζ, ?_, fun t x y h => (loc t h.1 (main t h.1).1 (main t h.1).2).1 x y h.2⟩
  classical
  unfold orderAt
  split_ifs with hi
  · have z : ζ = 0 := by
      unfold ζ Frame.pair
      rw [ite_eq_left (b_lt.mpr (ab_lt (Or.inl rfl) _))]
      exact hg.1 _ (entry_off hi)
    simp [z]
  obtain ⟨t, ht⟩ : ∃ t, D.ℓ i = t + 1 := ⟨D.ℓ i - 1, by have := D.ℓ_pos i; omega⟩
  have hlt : t < D.ℓ i := by omega
  have l2 := (loc t hlt (main t hlt).1 (main t hlt).2).2
  have hfinal : D.F.pair g (D.S i t) (D.b i t .b) (D.b i t (.col (D.d i t))) = 0 := by
    unfold Frame.pair
    rw [ite_eq_left (b_lt.mpr (ab_lt (Or.inr rfl) _))]
    have e := hg.1 _ (output_off hi)
    unfold output port at e
    rw [ht, Nat.add_sub_cancel] at e
    exact e
  rw [hfinal] at l2
  have e : 2 * D.X i t - (2 * D.X i t - D.X i (t + 1)) = D.m i := by
    rw [← D.X_last, ht]; ring
  rw [e] at l2
  have l3 := congrArg (fun z => D.signAt i t • z) l2
  simp only [smul_zero, smul_smul, ← mul_assoc, signAt_sq, one_mul, natCast_zsmul] at l3
  exact l3.symm

end Solutions
/-! ### The universal solution -/

open Classical in
/-- The order to which a generator belongs, and its coefficient. -/
noncomputable def coordinate [Inhabited ι] (D : Setup V s k N A ι) (q : Finset V) : ι × ℤ :=
  if h : ∃ p : ι × ℕ × Aux × Aux, D.wideAt p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
      q = D.F.face (D.S p.1 p.2.1) {D.b p.1 p.2.1 p.2.2.1, D.b p.1 p.2.1 p.2.2.2} then
    let p := h.choose
    (p.1, (if p.2.2.1 < p.2.2.2 then 1 else -1) * (D.signAt p.1 p.2.1 *
      coef (D.c p.1 p.2.1) (D.d p.1 p.2.1) (D.θ p.1 p.2.1) (D.X p.1 p.2.1) p.2.2.1 p.2.2.2))
  else (default, 0)

variable [Inhabited ι]

omit [Fintype V] in
theorem coordinate_live {i : ι} {t : ℕ} {x y : Aux} (h : D.wideAt i t x y) :
    D.coordinate (D.F.face (D.S i t) {D.b i t x, D.b i t y}) = (i, (if x < y then 1 else -1) *
      (D.signAt i t * coef (D.c i t) (D.d i t) (D.θ i t) (D.X i t) x y)) := by
  have hex : ∃ p : ι × ℕ × Aux × Aux, D.wideAt p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
      D.F.face (D.S i t) {D.b i t x, D.b i t y} = D.F.face (D.S p.1 p.2.1) {D.b p.1 p.2.1 p.2.2.1, D.b p.1 p.2.1 p.2.2.2} :=
    ⟨(i, t, x, y), h, rfl⟩
  unfold coordinate
  rw [dite_eq_left hex]
  obtain ⟨a, b⟩ := hex.choose_spec
  obtain ⟨e1, e2, e3, e4⟩ := wide_decode h a b
  simp only [← e1, ← e2, ← e3, ← e4]

omit [Fintype V] in
theorem coordinate_dead {q : Finset V} (h : q ∉ D.wide) : (D.coordinate q).2 = 0 := by
  unfold coordinate
  rw [dite_eq_right]
  rintro ⟨⟨i, t, x, y⟩, h1, h2⟩
  exact h ⟨i, t, x, y, h1, h2⟩

variable [DecidableEq ι]

/-- The universal solution. -/
noncomputable def character (D : Setup V s k N A ι) (J : Set ι) (q : Finset V) : ∀ i, ZMod (D.orderAt J i) :=
  Pi.single (D.coordinate q).1 ((D.coordinate q).2 : ZMod (D.orderAt J (D.coordinate q).1))

omit [Fintype V] in
theorem character_dead (J : Set ι) (q : Finset V) (h : q ∉ D.wide) : (D.character J) q = 0 := by
  unfold character; rw [coordinate_dead h, Int.cast_zero, Pi.single_zero]

omit [Fintype V] in
theorem character_pair (J : Set ι) {i : ι} {t : ℕ} (ht : t < D.ℓ i) (x y : Aux) :
    D.F.pair (D.character J) (D.S i t) (D.b i t x) (D.b i t y) = Pi.single i
      ((D.signAt i t * coef (D.c i t) (D.d i t) (D.θ i t) (D.X i t) x y : ℤ) : ZMod (D.orderAt J i)) := by
  have live : ∀ x y, D.wideAt i t x y → D.F.pair (D.character J) (D.S i t) (D.b i t x) (D.b i t y) = Pi.single i
      ((D.signAt i t * coef (D.c i t) (D.d i t) (D.θ i t) (D.X i t) x y : ℤ) : ZMod (D.orderAt J i)) := by
    intro x y h
    unfold Frame.pair character
    rw [coordinate_live h]
    simp only [b_lt]
    split_ifs with hxy
    · rw [one_mul]
    · rw [← Pi.single_neg, ← Int.cast_neg]; congr 2; ring
  have h1 : ∀ M x, (D.character J) (D.F.face M {x}) = 0 := fun M x => wide_vanish (character_dead J) M _ (by simp)
  by_cases h : D.wideAt i t x y
  · exact live x y h
  by_cases h' : D.wideAt i t y x
  · rw [D.F.pair_symm _ (h1 _) (D.b i t y) (D.b i t x), live y x h', ← Pi.single_neg, ← Int.cast_neg]
    congr 2; unfold coef; ring
  · rw [wide_dead (character_dead J) ht h h']
    rcases coef_dead (X := D.X i t) (D.digit i t ht) (fun a => h ⟨ht, a⟩) (fun a => h' ⟨ht, a⟩)
      with e | ⟨l, e⟩
    · change coef (D.c i t) (D.d i t) (D.θ i t) (D.X i t) x y = 0 at e
      rw [e, mul_zero, Int.cast_zero, Pi.single_zero]
    · contradiction

omit [Fintype V] in
theorem character_satisfies (J : Set ι) : Satisfies D.wide D.relations (D.character J) := by
  refine ⟨character_dead J, ?_⟩
  rintro f (⟨i, t, x, y, z, ht, h, rfl⟩ | ⟨i, t, x, ht, hx, rfl⟩)
  · obtain ⟨n1, n2, n3⟩ := h.ne (c_ne_d ht)
    rw [D.F.facetSum_tri _ (fun M w hw => wide_vanish (character_dead J) M w (by omega)) (b_ne n1) (b_ne n2) (b_ne n3),
      character_pair J ht, character_pair J ht, character_pair J ht, ← Pi.single_add, ← Pi.single_add, ← Int.cast_add,
      ← Int.cast_add, ← mul_add, ← mul_add,
      coef_tri (c_ne_d ht) (fun e => by rw [e]; exact D.X_zero i) h, mul_zero, Int.cast_zero,
      Pi.single_zero]
  · rw [(transit_spec ht hx).2.2 _ (D.character J) (character_dead J)]
    have p : ∀ u M, (D.character J) (D.F.face M {D.b i u x, D.b i u (.col (D.d i t))}) =
        D.F.pair (D.character J) M (D.b i u x) (D.b i u (.col (D.d i t))) := by
      intro u M; unfold Frame.pair; rw [ite_eq_left (b_lt.mpr (ab_lt hx _))]
    rw [p, p, character_pair J ht, character_pair J (by omega), ← Pi.single_smul, zsmul_eq_mul, ← Int.cast_mul]
    congr 2
    have hcd := c_ne_d (D := D) (i := i) (t := t) (by omega)
    have e : 2 * D.X i t - D.θ i t = D.X i (t + 1) := by unfold θ; ring
    rw [c_succ, show D.signAt i (t + 1) = D.phase i t * D.signAt i t from rfl, mul_assoc]
    rcases hx with rfl | rfl
    · simp [coef, half]
    · simp [coef, half, hcd.symm, e]
/-! ### Counting -/

omit [Fintype V] [Inhabited ι] [DecidableEq ι] in
theorem relation_count [Finite V] : D.relations.ncard ≤ D.R.ncard := by
  classical
  -- the extra face that corresponds to an oriented live pair
  let r : ι → ℕ → Aux → Aux → Finset V := fun i t x y =>
    match x, y with
    | .a, .col κ => if κ = D.d i t then D.F.face (D.S i t) {D.b i t .a, D.b i t (.col (D.c i t)), D.b i t (.col (D.d i t))}
        else if t = 0 then D.F.face (D.S i t) {D.b i t .a, D.b i t .b, D.b i t (.col (D.c i t))}
        else D.transit i (t - 1) .a
    | .b, .p => D.F.face (D.S i t) {D.b i t .b, D.b i t (.col (D.c i t)), D.b i t .p}
    | .q, .col κ => if κ = D.d i t then D.F.face (D.S i t) {D.b i t .q, D.b i t (.col (D.c i t)), D.b i t (.col (D.d i t))}
        else D.F.face (D.S i t) {D.b i t .b, D.b i t .q, D.b i t (.col (D.c i t))}
    | .b, .col κ => if κ = D.d i t then D.transit i t .b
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
  have hsub : D.relations ⊆ ρ '' D.R := by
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

end HomotopyTypes.Blocks.Setup

module
/-
PHYSICS-NOGO-C01-LEAN-001 R1 — P1: local extension of colorings.

Everything here is about actual matrix subgroups of `SO₃(ℚ)`:
* `Octa = SO₃(ℤ)` (order 24), `Kline d` (order 6), `Dih = K ∪ zK` (order 12).
Finite checks use `decide +kernel` (evaluation by the Lean kernel).
`native_decide` is not used.
-/
public import PHYSICS_NOGO_C01_LEAN_R1_STATEMENT
@[expose] public section


open Matrix

namespace KSProbe

abbrev M3 := Matrix (Fin 3) (Fin 3) ℚ

/-! ## A general extension principle for finite tables -/

section Table
variable {G : Type*} [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `m` lists the involutions of `H` without repetition, and `third` lists the products of commuting involutions `m p ≠ m q`. -/
structure InvolTable (H : Subgroup G) (m : ι → G) (third : ι → ι → Option ι) : Prop where
  inj : Function.Injective m
  mem : ∀ p, m p ∈ H ∧ IsInvol (m p)
  surj : ∀ r ∈ H, IsInvol r → ∃ p, m p = r
  table : ∀ p q t, third p q = some t ↔
    (m p ≠ m q ∧ m p * m q = m q * m p ∧ m p * m q = m t)

omit [Fintype ι] [DecidableEq ι] in
theorem InvolTable.isKS_iff {H : Subgroup G} {m : ι → G} {third : ι → ι → Option ι}
    (T : InvolTable H m third) (f : G → Bool) :
    IsKS H f ↔ ∀ p q t, third p q = some t →
      (f (m p)).toNat + (f (m q)).toNat + (f (m t)).toNat = 1 := by
  constructor
  · intro hf p q t h
    obtain ⟨h1, h2, h3⟩ := (T.table p q t).1 h
    have := hf _ _ (T.mem p).1 (T.mem q).1 (T.mem p).2 (T.mem q).2 h1 h2
    rwa [h3] at this
  · intro hf r s hr hs hri hsi hne hc
    obtain ⟨p, rfl⟩ := T.surj r hr hri
    obtain ⟨q, rfl⟩ := T.surj s hs hsi
    obtain ⟨t, ht⟩ := T.surj _ (H.mul_mem hr hs) (hri.mul hsi hne hc)
    rw [← ht]
    exact hf p q t ((T.table p q t).2 ⟨hne, hc, ht.symm⟩)

theorem InvolTable.exists_isKS {H : Subgroup G} {m : ι → G} {third : ι → ι → Option ι}
    (T : InvolTable H m third) (f' : ι → Bool)
    (hf' : ∀ p q t, third p q = some t →
      (f' p).toNat + (f' q).toNat + (f' t).toNat = 1) :
    ∃ f : G → Bool, IsKS H f ∧ ∀ p, f (m p) = f' p := by
  classical
  have hv : ∀ p, (fun g => decide (∃ p, m p = g ∧ f' p = true)) (m p) = f' p := by
    intro p
    by_cases h : f' p = true
    · simp only [h, decide_eq_true_eq]
      exact ⟨p, rfl, h⟩
    · simp only [Bool.not_eq_true] at h
      simp only [h, decide_eq_false_iff_not]
      rintro ⟨q, hq, h'⟩
      rw [T.inj hq, h] at h'
      exact Bool.noConfusion h'
  refine ⟨fun g => decide (∃ p, m p = g ∧ f' p = true), (T.isKS_iff _).2 ?_, hv⟩
  intro p q t h
  have e := hf' p q t h
  rw [← hv p, ← hv q, ← hv t] at e
  exact e

end Table

/-! ## The group `O = SO₃(ℤ)` -/

/-- `O = SO₃(ℤ)`: elements of `SO₃(ℚ)` with integral entries. -/
def Octa : Subgroup SO3 := entriesIn (Int.castRingHom ℚ).range

/-- The six integral unit vectors. -/
def unitRow : Fin 6 → Fin 3 → ℚ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-- The list of the elements of `O`. -/
def OList : List M3 :=
  ((List.finRange 6 ×ˢ List.finRange 6 ×ˢ List.finRange 6).map
    fun x => (of ![unitRow x.1, unitRow x.2.1, unitRow x.2.2] : M3)).filter
    fun M => M * Mᵀ = 1 ∧ M.det = 1

theorem unitRow_of_norm_one (r : Fin 3 → ℚ) (hr : ∀ j, r j ∈ (Int.castRingHom ℚ).range)
    (h : r 0 * r 0 + r 1 * r 1 + r 2 * r 2 = 1) : ∃ x, r = unitRow x := by
  obtain ⟨a, ha⟩ := hr 0
  obtain ⟨b, hb⟩ := hr 1
  obtain ⟨c, hc⟩ := hr 2
  simp only [eq_intCast] at ha hb hc
  rw [← ha, ← hb, ← hc] at h
  have h' : a * a + b * b + c * c = 1 := by exact_mod_cast h
  have ha1 : a ≤ 1 := by nlinarith
  have ha2 : -1 ≤ a := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hb2 : -1 ≤ b := by nlinarith
  have hc1 : c ≤ 1 := by nlinarith
  have hc2 : -1 ≤ c := by nlinarith
  have hr' : r = ![(a : ℚ), b, c] := by
    ext j; fin_cases j <;> simp [ha, hb, hc]
  rw [hr']
  clear hr' ha hb hc hr h
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first
    | (exfalso; revert h'; decide)
    | decide +kernel

theorem mem_Octa_iff (g : SO3) : g ∈ Octa ↔ g.1 ∈ OList := by
  constructor
  · intro hg
    have hn : ∀ i, g.1 i 0 * g.1 i 0 + g.1 i 1 * g.1 i 1 + g.1 i 2 * g.1 i 2 = 1 := by
      intro i
      have := congrFun (congrFun (SO3.mul_transpose g) i) i
      simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
    obtain ⟨x, hx⟩ := unitRow_of_norm_one (g.1 0) (hg 0) (hn 0)
    obtain ⟨y, hy⟩ := unitRow_of_norm_one (g.1 1) (hg 1) (hn 1)
    obtain ⟨z, hz⟩ := unitRow_of_norm_one (g.1 2) (hg 2) (hn 2)
    unfold OList
    rw [List.mem_filter]
    refine ⟨List.mem_map.2 ⟨(x, y, z), by simp, ?_⟩, ?_⟩
    · ext i j
      fin_cases i <;> simp [← hx, ← hy, ← hz]
    · simpa using ⟨SO3.mul_transpose g, (mem_specialOrthogonalGroup_iff.1 g.2).2⟩
  · intro hg i j
    have key : ∀ x : Fin 6, ∀ j, unitRow x j ∈ (Int.castRingHom ℚ).range := by
      have h : ∀ x j, (unitRow x j).den = 1 := by decide +kernel
      exact fun x j => ⟨(unitRow x j).num, (Rat.den_eq_one_iff _).1 (h x j)⟩
    unfold OList at hg
    rw [List.mem_filter] at hg
    obtain ⟨⟨x, y, z⟩, -, h⟩ := List.mem_map.1 hg.1
    rw [← h]
    fin_cases i
    exacts [key x j, key y j, key z j]

theorem OList_valid : ∀ M ∈ OList, M ∈ specialOrthogonalGroup (Fin 3) ℚ := by
  intro M hM
  have := (List.mem_filter.1 hM).2
  simp only [decide_eq_true_eq] at this
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  exact ⟨this.1, this.2⟩

/-- A subgroup of `SO₃(ℚ)` listed by a duplicate-free list has the length as its order. -/
theorem card_of_list (H : Subgroup SO3) (L : List M3) (hnd : L.Nodup)
    (hmem : ∀ g : SO3, g ∈ H ↔ g.1 ∈ L)
    (hval : ∀ M ∈ L, M ∈ specialOrthogonalGroup (Fin 3) ℚ) : Nat.card H = L.length := by
  classical
  have e : H ≃ {M // M ∈ L.toFinset} :=
    { toFun := fun g => ⟨g.1.1, List.mem_toFinset.2 ((hmem g.1).1 g.2)⟩
      invFun := fun M => ⟨⟨M.1, hval _ (List.mem_toFinset.1 M.2)⟩,
        (hmem _).2 (List.mem_toFinset.1 M.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup hnd]

/-- `|O| = 24`. -/
theorem card_Octa : Nat.card Octa = 24 := by
  rw [card_of_list Octa OList (by decide +kernel) mem_Octa_iff OList_valid]
  decide +kernel

/-! ### The nine involutions and the four Klein four-subgroups of `O` -/

/-- Axes of the involutions of `O`.  `(0,i)`: `e_i`; `(1,i)`: `e_j + e_k`;
`(2,i)`: `e_j - e_k` (up to sign), where `{i,j,k} = {0,1,2}`. -/
def axO (p : Fin 3 × Fin 3) : Fin 3 → ℚ :=
  match p.1 with
  | 0 => Pi.single p.2 1
  | 1 => Pi.single (p.2 + 1) 1 + Pi.single (p.2 + 2) 1
  | 2 => Pi.single (p.2 + 1) 1 - Pi.single (p.2 + 2) 1

theorem axO_ne : ∀ p, axO p ≠ 0 := by decide +kernel

/-- The nine involutions `a_i`, `t_i⁺`, `t_i⁻`. -/
def invO (p : Fin 3 × Fin 3) : SO3 := rot (axO p) (axO_ne p)

/-- Products of commuting involutions in `O`. -/
def thirdO (p q : Fin 3 × Fin 3) : Option (Fin 3 × Fin 3) :=
  if p.1 = 0 ∧ q.1 = 0 then (if p.2 ≠ q.2 then some (0, -(p.2 + q.2)) else none)
  else if p.2 ≠ q.2 ∨ p.1 = q.1 then none
  else some (-(p.1 + q.1), p.2)

theorem tableO : InvolTable Octa invO thirdO where
  inj := by
    have h : ∀ p q, rotM (axO p) = rotM (axO q) → p = q := by decide +kernel
    exact fun p q hpq => h p q (congrArg Subtype.val hpq)
  mem p := by
    have h : ∀ p, rotM (axO p) ∈ OList := by decide +kernel
    exact ⟨(mem_Octa_iff _).2 (h p), rot_isInvol _⟩
  surj := by
    have h : ∀ M ∈ OList, M ≠ 1 → M * M = 1 → ∃ p, rotM (axO p) = M := by decide +kernel
    intro r hr hri
    obtain ⟨p, hp⟩ := h r.1 ((mem_Octa_iff _).1 hr) (fun h => hri.1 (Subtype.ext h))
      (congrArg Subtype.val hri.2)
    exact ⟨p, Subtype.ext hp⟩
  table := by
    have h : ∀ p q t, thirdO p q = some t ↔
        (rotM (axO p) ≠ rotM (axO q) ∧
          rotM (axO p) * rotM (axO q) = rotM (axO q) * rotM (axO p) ∧
          rotM (axO p) * rotM (axO q) = rotM (axO t)) := by decide +kernel
    intro p q t
    rw [h p q t]
    simp only [ne_eq, Subtype.ext_iff]
    rfl

/-- Formula (4.1): the KS condition on `O` consists of four equations, one for
`{1,a₁,a₂,a₃}` and one for each `{1,a_i,t_i⁺,t_i⁻}`. -/
theorem isKS_Octa_iff (f : SO3 → Bool) :
    IsKS Octa f ↔
      (f (invO (0, 0))).toNat + (f (invO (0, 1))).toNat + (f (invO (0, 2))).toNat = 1 ∧
      ∀ i, (f (invO (0, i))).toNat + (f (invO (1, i))).toNat + (f (invO (2, i))).toNat = 1 := by
  rw [tableO.isKS_iff]
  -- every triple of the table is a rearrangement of one of the four blocks
  have h : ∀ p q t, thirdO p q = some t →
      [p, q, t].Perm [(0, 0), (0, 1), (0, 2)] ∨
      ∃ i, [p, q, t].Perm [(0, i), (1, i), (2, i)] := by decide +kernel
  constructor
  · intro H
    exact ⟨H _ _ _ (by decide), fun i => H _ _ _ (by revert i; decide)⟩
  · rintro ⟨H0, H1⟩ p q t ht
    rcases h p q t ht with e | ⟨i, e⟩
    · have := (e.map fun p => (f (invO p)).toNat).sum_eq
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
      omega
    · have := (e.map fun p => (f (invO p)).toNat).sum_eq
      have := H1 i
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
      omega

/-! ## The groups `K_ℓ'` -/

/-- The four body diagonals; `diag 0 = (1,1,1) = ℓ`. -/
def diag : Fin 4 → Fin 3 → ℚ := ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1]]

/-- `K_ℓ'`: the elements of `O` that preserve the line spanned by `ℓ' = diag d`. -/
def Kline (d : Fin 4) : Subgroup SO3 where
  carrier := {g | g ∈ Octa ∧ (g.1 *ᵥ diag d = diag d ∨ g.1 *ᵥ diag d = -diag d)}
  one_mem' := ⟨Octa.one_mem, Or.inl (by simp)⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨Octa.mul_mem ha hb, ?_⟩
    change (a.1 * b.1) *ᵥ _ = _ ∨ (a.1 * b.1) *ᵥ _ = _
    rw [← Matrix.mulVec_mulVec]
    rcases hb' with h | h <;> rcases ha' with h' | h' <;> rw [h] <;>
      simp [Matrix.mulVec_neg, h']
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨Octa.inv_mem ha, ?_⟩
    rw [SO3.coe_inv]
    have h1 : a.1ᵀ *ᵥ (a.1 *ᵥ diag d) = diag d := by
      rw [Matrix.mulVec_mulVec, SO3.transpose_mul, Matrix.one_mulVec]
    rcases ha' with h | h
    · left; rwa [h] at h1
    · right; rw [h, Matrix.mulVec_neg] at h1; rw [← h1, neg_neg, ← h1]; simp [h1]

/-- `K = K_ℓ` for `ℓ = (1,1,1)`. -/
abbrev K : Subgroup SO3 := Kline 0

def KList (d : Fin 4) : List M3 :=
  OList.filter fun M => M *ᵥ diag d = diag d ∨ M *ᵥ diag d = -diag d

theorem mem_Kline_iff (d : Fin 4) (g : SO3) : g ∈ Kline d ↔ g.1 ∈ KList d := by
  unfold KList
  rw [List.mem_filter, ← mem_Octa_iff]
  simp only [decide_eq_true_eq]
  rfl

/-- `|K_ℓ'| = 6` (Lemma 4.3(a) for `K`). -/
theorem card_Kline (d : Fin 4) : Nat.card (Kline d) = 6 := by
  have h1 : ∀ d, (KList d).Nodup := by decide +kernel
  have h2 : ∀ d, (KList d).length = 6 := by decide +kernel
  rw [card_of_list (Kline d) (KList d) (h1 d) (mem_Kline_iff d)
    (fun M hM => OList_valid M (List.mem_filter.1 hM).1), h2]

/-- Index of the involution `s_i(ℓ')`: it is `t_i⁻` if `ℓ'_j = ℓ'_k` and `t_i⁺` otherwise. -/
def sIdx (d : Fin 4) (i : Fin 3) : Fin 3 × Fin 3 :=
  if diag d (i + 1) = diag d (i + 2) then (2, i) else (1, i)

/-- The involutions `s_i(ℓ')`. -/
def sK (d : Fin 4) (i : Fin 3) : SO3 := invO (sIdx d i)

/-- Lemma 4.5(a), first part: exactly one of `t_i⁺, t_i⁻` lies in `K_ℓ'`, namely `s_i(ℓ')`. -/
theorem sK_spec (d : Fin 4) (i : Fin 3) :
    (invO (1, i) ∈ Kline d ∧ invO (2, i) ∉ Kline d ∧ sK d i = invO (1, i)) ∨
    (invO (2, i) ∈ Kline d ∧ invO (1, i) ∉ Kline d ∧ sK d i = invO (2, i)) := by
  have h : ∀ d i, (rotM (axO (1, i)) ∈ KList d ∧ rotM (axO (2, i)) ∉ KList d ∧
        sIdx d i = (1, i)) ∨
      (rotM (axO (2, i)) ∈ KList d ∧ rotM (axO (1, i)) ∉ KList d ∧ sIdx d i = (2, i)) := by
    decide +kernel
  simp only [mem_Kline_iff]
  rcases h d i with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2, by rw [sK, h3]⟩
  · exact Or.inr ⟨h1, h2, by rw [sK, h3]⟩

/-- Lemma 4.5(a), second part: the involutions of `K_ℓ'` are `s_1(ℓ'), s_2(ℓ'), s_3(ℓ')`. -/
theorem invol_Kline_iff (d : Fin 4) (r : SO3) :
    (r ∈ Kline d ∧ IsInvol r) ↔ ∃ i, r = sK d i := by
  have h : ∀ d, ∀ M ∈ KList d, M ≠ 1 → M * M = 1 → ∃ i, M = rotM (axO (sIdx d i)) := by
    decide +kernel
  have h' : ∀ d i, rotM (axO (sIdx d i)) ∈ KList d := by decide +kernel
  constructor
  · rintro ⟨hr, hri⟩
    obtain ⟨i, hi⟩ := h d r.1 ((mem_Kline_iff _ _).1 hr) (fun h => hri.1 (Subtype.ext h))
      (congrArg Subtype.val hri.2)
    exact ⟨i, Subtype.ext hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(mem_Kline_iff _ _).2 (h' d i), rot_isInvol (axO_ne _)⟩

theorem sK_injective (d : Fin 4) : Function.Injective (sK d) := by
  have h : ∀ d i j, sIdx d i = sIdx d j → i = j := by decide +kernel
  exact fun i j hij => h d i j (tableO.inj hij)

/-! ## The group `D` -/

/-- `z = R_ℓ`, the rotation through `π` about `(1,1,1)`. -/
def z : SO3 := rot (diag 0) (by decide +kernel)

theorem z_sq : z * z = 1 := (rot_isInvol _).2

theorem z_comm {g : SO3} (hg : g ∈ K) : z * g = g * z := by
  have h : ∀ M ∈ KList 0, rotM (diag 0) * M = M * rotM (diag 0) := by decide +kernel
  exact Subtype.ext (h g.1 ((mem_Kline_iff _ _).1 hg))

theorem z_not_mem_Octa : z ∉ Octa := by
  rw [mem_Octa_iff]
  have h : rotM (diag 0) ∉ OList := by decide +kernel
  exact h

/-- `D = K ∪ zK` (Lemma 4.3(b)).  In the manuscript `D` is the stabilizer of the midpoint `m`;
that `Γ_m = K ∪ zK` is part of the tree geometry and is not proved in this project. -/
def Dih : Subgroup SO3 where
  carrier := {g | g ∈ K ∨ z * g ∈ K}
  one_mem' := Or.inl K.one_mem
  mul_mem' := by
    have hz := z_sq
    rintro a b (ha | ha) (hb | hb)
    · exact Or.inl (K.mul_mem ha hb)
    · right
      have : z * (a * b) = a * (z * b) := by rw [← mul_assoc, z_comm ha, mul_assoc]
      rw [this]; exact K.mul_mem ha hb
    · right
      rw [← mul_assoc]; exact K.mul_mem ha hb
    · left
      have : a * b = (z * a) * (z * b) := by
        rw [← mul_assoc (z * a) z b, ← z_comm ha, ← mul_assoc, hz, one_mul]
      rw [this]; exact K.mul_mem ha hb
  inv_mem' := by
    rintro a (ha | ha)
    · exact Or.inl (K.inv_mem ha)
    · right
      have h1 := K.inv_mem ha
      have : z * a⁻¹ = (z * a)⁻¹ := by
        have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_left z_sq
        have h2 := z_comm h1
        rw [_root_.mul_inv_rev, hzi] at h2 ⊢
        rw [mul_assoc, z_sq, mul_one] at h2
        have h3 : a⁻¹ = z * (a⁻¹ * z) := h2.symm
        calc z * a⁻¹ = z * (z * (a⁻¹ * z)) := by rw [← h3]
          _ = a⁻¹ * z := by rw [← mul_assoc, z_sq, one_mul]
      rw [this]; exact h1

theorem mem_Dih_iff (g : SO3) : g ∈ Dih ↔ g ∈ K ∨ z * g ∈ K := Iff.rfl

def DList : List M3 := KList 0 ++ (KList 0).map fun M => rotM (diag 0) * M

theorem mem_Dih_iff_list (g : SO3) : g ∈ Dih ↔ g.1 ∈ DList := by
  rw [mem_Dih_iff, DList, List.mem_append, List.mem_map, ← mem_Kline_iff]
  refine or_congr Iff.rfl ⟨fun h => ?_, ?_⟩
  · refine ⟨(z * g).1, (mem_Kline_iff 0 _).1 h, ?_⟩
    have : z * (z * g) = g := by rw [← mul_assoc, z_sq, one_mul]
    exact congrArg Subtype.val this
  · rintro ⟨M, hM, h⟩
    have hv : M ∈ specialOrthogonalGroup (Fin 3) ℚ := OList_valid M (List.mem_filter.1 hM).1
    have hk : (⟨M, hv⟩ : SO3) ∈ K := (mem_Kline_iff 0 ⟨M, hv⟩).2 hM
    have : g = z * ⟨M, hv⟩ := Subtype.ext h.symm
    rw [this, ← mul_assoc, z_sq, one_mul]
    exact hk

/-- `|D| = 12` (Lemma 4.3(b)). -/
theorem card_Dih : Nat.card Dih = 12 := by
  rw [card_of_list Dih DList (by decide +kernel) mem_Dih_iff_list]
  · decide +kernel
  · intro M hM
    rcases List.mem_append.1 hM with h | h
    · exact OList_valid M (List.mem_filter.1 h).1
    · obtain ⟨N, hN, rfl⟩ := List.mem_map.1 h
      exact Submonoid.mul_mem _ z.2 (OList_valid N (List.mem_filter.1 hN).1)

/-- `z` is central in `D` (Lemma 4.3(b)). -/
theorem z_central {g : SO3} (hg : g ∈ Dih) : z * g = g * z := by
  rcases hg with h | h
  · exact z_comm h
  · have h1 := z_comm h
    rw [← mul_assoc, z_sq, one_mul] at h1
    have : g * z = z * (z * g * z) := by
      rw [mul_assoc z g z, ← mul_assoc z z, z_sq, one_mul]
    rw [this, ← h1]

/-- `O ∩ D = K`. -/
theorem Octa_inf_Dih : Octa ⊓ Dih = K := by
  ext g
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact h2
    · exfalso
      apply z_not_mem_Octa
      have : z = z * g * g⁻¹ := by group
      rw [this]
      exact Octa.mul_mem h2.1 (Octa.inv_mem h1)
  · exact fun h => ⟨h.1, Or.inl h⟩

/-- Axes of the seven involutions of `D`: `none ↦ z`, `some (false,i) ↦ s_i`,
`some (true,i) ↦ z s_i`. -/
def axD : Option (Bool × Fin 3) → Fin 3 → ℚ
  | none => ![1, 1, 1]
  | some (false, i) => axO (2, i)
  | some (true, i) => ![![2, -1, -1], ![1, -2, 1], ![1, 1, -2]] i

theorem axD_ne : ∀ p, axD p ≠ 0 := by decide +kernel

def invD (p : Option (Bool × Fin 3)) : SO3 := rot (axD p) (axD_ne p)

theorem invD_none : invD none = z := rfl

theorem invD_s (i : Fin 3) : invD (some (false, i)) = sK 0 i := by
  have h : ∀ i, sIdx 0 i = (2, i) := by decide +kernel
  apply Subtype.ext
  change rotM (axO (2, i)) = rotM (axO (sIdx 0 i))
  rw [h]

theorem invD_zs (i : Fin 3) : invD (some (true, i)) = z * sK 0 i := by
  have h : ∀ i, rotM (axD (some (true, i))) = rotM (diag 0) * rotM (axO (sIdx 0 i)) := by
    decide +kernel
  exact Subtype.ext (h i)

def thirdD : Option (Bool × Fin 3) → Option (Bool × Fin 3) →
    Option (Option (Bool × Fin 3))
  | none, none => none
  | none, some (b, i) => some (some (!b, i))
  | some (b, i), none => some (some (!b, i))
  | some (b, i), some (b', i') => if i = i' ∧ b ≠ b' then some none else none

/-- Lemma 4.3(c): `D` has exactly the seven involutions `z, s_i, z s_i`, and the pairs of
commuting ones are those inside `{1, z, s_i, z s_i}`. -/
theorem tableD : InvolTable Dih invD thirdD where
  inj := by
    have h : ∀ p q, rotM (axD p) = rotM (axD q) → p = q := by decide +kernel
    exact fun p q hpq => h p q (congrArg Subtype.val hpq)
  mem p := by
    have h : ∀ p, rotM (axD p) ∈ DList := by decide +kernel
    exact ⟨(mem_Dih_iff_list _).2 (h p), rot_isInvol _⟩
  surj := by
    have h : ∀ M ∈ DList, M ≠ 1 → M * M = 1 → ∃ p, rotM (axD p) = M := by decide +kernel
    intro r hr hri
    obtain ⟨p, hp⟩ := h r.1 ((mem_Dih_iff_list _).1 hr) (fun h => hri.1 (Subtype.ext h))
      (congrArg Subtype.val hri.2)
    exact ⟨p, Subtype.ext hp⟩
  table := by
    have h : ∀ p q t, thirdD p q = some t ↔
        (rotM (axD p) ≠ rotM (axD q) ∧
          rotM (axD p) * rotM (axD q) = rotM (axD q) * rotM (axD p) ∧
          rotM (axD p) * rotM (axD q) = rotM (axD t)) := by decide +kernel
    intro p q t
    rw [h p q t]
    simp only [ne_eq, Subtype.ext_iff]
    rfl

/-! ## `O` and `D` are subgroups of `Γ` -/

theorem Octa_le_Gam : Octa ≤ Gam := by
  intro g hg i j
  obtain ⟨k, hk⟩ := hg i j
  exact ⟨0, k, by rw [← hk]; simp⟩

theorem z_mem_Gam : z ∈ Gam := by
  have h : ∀ i j, (rotM (diag 0) i j * 6 ^ 1).den = 1 := by decide +kernel
  intro i j
  refine ⟨1, (rotM (diag 0) i j * 6 ^ 1).num, ?_⟩
  change rotM (diag 0) i j * 6 ^ 1 = _
  exact ((Rat.den_eq_one_iff _).1 (h i j)).symm

theorem Dih_le_Gam : Dih ≤ Gam := by
  rintro g (h | h)
  · exact Octa_le_Gam h.1
  · have : g = z * (z * g) := by rw [← mul_assoc, z_sq, one_mul]
    rw [this]
    exact Gam.mul_mem z_mem_Gam (Octa_le_Gam h.1)

/-! ## The local extension lemmas -/

/-- **Lemma 4.6.** A KS coloring of `O` has the value `0` at one of the three involutions of
each `K_ℓ'`. -/
theorem lemma_4_6 (f : SO3 → Bool) (hf : IsKS Octa f) (d : Fin 4) :
    ∃ i, f (sK d i) = false := by
  obtain ⟨h0, h1⟩ := (isKS_Octa_iff f).1 hf
  have hi : ∃ i, f (invO (0, i)) = true := by
    by_contra hcon
    push Not at hcon
    simp only [ne_eq, Bool.not_eq_true] at hcon
    simp [hcon] at h0
  obtain ⟨i, hi⟩ := hi
  refine ⟨i, ?_⟩
  have h2 := h1 i
  rw [toNat_sum_eq_one_iff] at h2
  simp only [hi, Bool.true_eq_false, false_and, or_false, true_and] at h2
  rcases sK_spec d i with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
  exacts [h2.1, h2.2]

/-- The coloring in the proof of Lemma 4.7. -/
def colO (d : Fin 4) (ξ : Fin 3 → Bool) (p : Fin 3 × Fin 3) : Bool :=
  let i₀ : Fin 3 := if ξ 0 = false then 0 else if ξ 1 = false then 1 else 2
  if p.1 = 0 then decide (p.2 = i₀)
  else if p.2 = i₀ then false
  else if p = sIdx d p.2 then ξ p.2 else !ξ p.2

/-- **Lemma 4.7.** Values on the involutions of `K_ℓ'` that are not all `1` extend to a KS
coloring of `O`. -/
theorem lemma_4_7 (d : Fin 4) (ξ : Fin 3 → Bool) (hξ : ∃ i, ξ i = false) :
    ∃ f : SO3 → Bool, IsKS Octa f ∧ ∀ i, f (sK d i) = ξ i := by
  have h : ∀ d ξ, (∃ i, ξ i = false) →
      (∀ p q t, thirdO p q = some t →
        (colO d ξ p).toNat + (colO d ξ q).toNat + (colO d ξ t).toNat = 1) ∧
      ∀ i, colO d ξ (sIdx d i) = ξ i := by decide +kernel
  obtain ⟨h1, h2⟩ := h d ξ hξ
  obtain ⟨f, hf, hv⟩ := tableO.exists_isKS (colO d ξ) h1
  exact ⟨f, hf, fun i => by rw [sK, hv, h2]⟩

/-- Lemmas 4.6 and 4.7 together: the excluded pattern is exactly `(1,1,1)`. -/
theorem extends_to_Octa_iff (d : Fin 4) (ξ : Fin 3 → Bool) :
    (∃ f : SO3 → Bool, IsKS Octa f ∧ ∀ i, f (sK d i) = ξ i) ↔ ∃ i, ξ i = false := by
  refine ⟨?_, lemma_4_7 d ξ⟩
  rintro ⟨f, hf, h⟩
  obtain ⟨i, hi⟩ := lemma_4_6 f hf d
  exact ⟨i, by rw [← h, hi]⟩

/-- The coloring in the proof of Lemma 4.8. -/
def colD (ξ : Fin 3 → Bool) : Option (Bool × Fin 3) → Bool
  | none => false
  | some (false, i) => ξ i
  | some (true, i) => !ξ i

/-- **Lemma 4.8.** Arbitrary values on `s_1, s_2, s_3` extend to a KS coloring of `D`. -/
theorem lemma_4_8 (ξ : Fin 3 → Bool) :
    ∃ f : SO3 → Bool, IsKS Dih f ∧ ∀ i, f (sK 0 i) = ξ i := by
  have h : ∀ ξ, ∀ p q t, thirdD p q = some t →
      (colD ξ p).toNat + (colD ξ q).toNat + (colD ξ t).toNat = 1 := by decide +kernel
  obtain ⟨f, hf, hv⟩ := tableD.exists_isKS (colD ξ) (h ξ)
  exact ⟨f, hf, fun i => by rw [← invD_s, hv]; rfl⟩

end KSProbe

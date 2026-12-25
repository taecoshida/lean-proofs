module

public import HomotopyTypes.Homology
public import HomotopyTypes.Gadget

@[expose] public section

/-!
# Faces with a main part and an auxiliary part

The vertices are ordered as follows: the least vertex, then the main vertices, then the auxiliary
vertices. The relation of a triangle involves only the auxiliary part.
-/

open Finset

namespace HomotopyTypes

/-- Positions of the main and the auxiliary vertices. -/
structure Frame (V : Type) [LinearOrder V] [OrderBot V] (s : ℕ) where
  /-- The main vertices. -/
  main : Fin s → V
  /-- The auxiliary vertices. -/
  aux : Aux → V
  main_mono : StrictMono main
  aux_mono : StrictMono aux
  main_lt_aux : ∀ i x, main i < aux x
  bot_lt_main : ∀ i, ⊥ < main i
  bot_lt_aux : ∀ x, ⊥ < aux x

variable {V : Type} [LinearOrder V] [Fintype V] [OrderBot V] {s : ℕ} (F : Frame V s)

/-- The set with main part `M` and auxiliary part `w`. -/
def Frame.face (M : Finset (Fin s)) (w : Finset Aux) : Finset V := M.image F.main ∪ w.image F.aux

namespace Frame

omit [Fintype V] in
theorem mem_face_main {M : Finset (Fin s)} {w : Finset Aux} {i : Fin s} :
    F.main i ∈ F.face M w ↔ i ∈ M := by
  simp only [face, mem_union, mem_image]
  constructor
  · rintro (⟨j, hj, e⟩ | ⟨x, _, e⟩)
    · exact F.main_mono.injective e ▸ hj
    · exact absurd e (F.main_lt_aux i x).ne'
  · intro h; exact Or.inl ⟨i, h, rfl⟩

omit [Fintype V] in
theorem mem_face_aux {M : Finset (Fin s)} {w : Finset Aux} {x : Aux} :
    F.aux x ∈ F.face M w ↔ x ∈ w := by
  simp only [face, mem_union, mem_image]
  constructor
  · rintro (⟨j, _, e⟩ | ⟨y, hy, e⟩)
    · exact absurd e (F.main_lt_aux j x).ne
    · exact F.aux_mono.injective e ▸ hy
  · intro h; exact Or.inr ⟨x, h, rfl⟩

omit [Fintype V] in
theorem face_inj {M M' : Finset (Fin s)} {w w' : Finset Aux} (h : F.face M w = F.face M' w') :
    M = M' ∧ w = w' := by
  constructor
  · ext i; rw [← F.mem_face_main (w := w), h, F.mem_face_main]
  · ext x; rw [← F.mem_face_aux (M := M), h, F.mem_face_aux]

omit [Fintype V] in
theorem disj (M : Finset (Fin s)) (w : Finset Aux) :
    Disjoint (M.image F.main) (w.image F.aux) := by
  rw [disjoint_left]
  rintro v h1 h2
  obtain ⟨i, _, rfl⟩ := mem_image.mp h1
  obtain ⟨x, _, e⟩ := mem_image.mp h2
  exact (F.main_lt_aux i x).ne' e

omit [Fintype V] in
theorem face_card (M : Finset (Fin s)) (w : Finset Aux) :
    (F.face M w).card = M.card + w.card := by
  rw [face, card_union_of_disjoint (F.disj M w), card_image_of_injective _ F.main_mono.injective,
    card_image_of_injective _ F.aux_mono.injective]

omit [Fintype V] in
theorem bot_notMem (M : Finset (Fin s)) (w : Finset Aux) : ⊥ ∉ F.face M w := by
  simp only [face, mem_union, mem_image, not_or, not_exists, not_and]
  exact ⟨fun i _ => (F.bot_lt_main i).ne', fun x _ => (F.bot_lt_aux x).ne'⟩

omit [Fintype V] in
theorem erase_main {M : Finset (Fin s)} {w : Finset Aux} (i : Fin s) :
    (F.face M w).erase (F.main i) = F.face (M.erase i) w := by
  rw [face, face, erase_union_distrib, image_erase F.main_mono.injective]
  congr 1
  apply erase_eq_of_notMem
  rw [mem_image]
  rintro ⟨x, _, e⟩
  exact (F.main_lt_aux i x).ne' e

omit [Fintype V] in
theorem erase_aux {M : Finset (Fin s)} {w : Finset Aux} (x : Aux) :
    (F.face M w).erase (F.aux x) = F.face M (w.erase x) := by
  rw [face, face, erase_union_distrib, image_erase F.aux_mono.injective]
  congr 1
  apply erase_eq_of_notMem
  rw [mem_image]
  rintro ⟨i, _, e⟩
  exact (F.main_lt_aux i x).ne e

omit [Fintype V] in
theorem incidence_main (M : Finset (Fin s)) (w : Finset Aux) (i : Fin s) :
    incidence (F.main i) (F.face M w) = incidence i M := by
  unfold incidence
  congr 1
  rw [face, filter_union, card_union_of_disjoint (disjoint_filter_filter (F.disj M w)),
    filter_image, filter_image, card_image_of_injective _ F.main_mono.injective]
  have : w.filter (fun x => F.aux x < F.main i) = ∅ :=
    filter_eq_empty_iff.mpr fun x _ => (F.main_lt_aux i x).not_gt
  rw [this, image_empty, card_empty, add_zero]
  simp only [F.main_mono.lt_iff_lt]

omit [Fintype V] in
theorem incidence_aux (M : Finset (Fin s)) (w : Finset Aux) (x : Aux) :
    incidence (F.aux x) (F.face M w) = (-1) ^ M.card * incidence x w := by
  unfold incidence
  rw [← pow_add]
  congr 1
  rw [face, filter_union, card_union_of_disjoint (disjoint_filter_filter (F.disj M w)),
    filter_image, filter_image, card_image_of_injective _ F.main_mono.injective,
    card_image_of_injective _ F.aux_mono.injective]
  have : M.filter (fun i => F.main i < F.aux x) = M :=
    filter_eq_self.mpr fun i _ => F.main_lt_aux i x
  rw [this]
  simp only [F.aux_mono.lt_iff_lt]

variable {H : Type} [AddCommGroup H] (g : Finset V → H)

omit [Fintype V] in
theorem facetSum_face (M : Finset (Fin s)) (w : Finset Aux) :
    facetSum g (F.face M w) =
      ∑ i ∈ M, incidence i (M.erase i) • g (F.face (M.erase i) w) +
        ∑ x ∈ w, ((-1) ^ M.card * incidence x (w.erase x)) • g (F.face M (w.erase x)) := by
  rw [facetSum]
  conv_lhs => rw [show F.face M w = M.image F.main ∪ w.image F.aux from rfl]
  rw [sum_union (F.disj M w), sum_image fun _ _ _ _ h => F.main_mono.injective h,
    sum_image fun _ _ _ _ h => F.aux_mono.injective h]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    change incidence (F.main i) ((F.face M w).erase _) • g ((F.face M w).erase _) = _
    rw [F.erase_main, F.incidence_main]
  · refine sum_congr rfl fun x _ => ?_
    change incidence (F.aux x) ((F.face M w).erase _) • g ((F.face M w).erase _) = _
    rw [F.erase_aux, F.incidence_aux]

/-- The value at an oriented pair. -/
def pair (M : Finset (Fin s)) (x y : Aux) : H :=
  if x < y then g (F.face M {x, y}) else -g (F.face M {x, y})

omit [Fintype V] in
theorem pair_symm {M : Finset (Fin s)} (h1 : ∀ x, g (F.face M {x}) = 0) (x y : Aux) :
    F.pair g M y x = -F.pair g M x y := by
  unfold pair
  rcases lt_trichotomy x y with h | rfl | h
  · rw [ite_eq_right h.not_gt, ite_eq_left h, pair_comm]
  · simp [h1]
  · rw [ite_eq_left h, ite_eq_right h.not_gt, pair_comm, neg_neg]

omit [Fintype V] in
/-- The relation of a triangle, up to sign. -/
theorem facetSum_tri {M : Finset (Fin s)} (h3 : ∀ M' w, w.card = 3 → g (F.face M' w) = 0)
    {x y z : Aux} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    facetSum g (F.face M {x, y, z}) = 0 ↔
      F.pair g M x y + F.pair g M y z + F.pair g M z x = 0 := by
  have sorted : ∀ {x y z : Aux}, x < y → y < z → facetSum g (F.face M {x, y, z}) =
      ((-1 : ℤ) ^ M.card) • (F.pair g M x y + F.pair g M y z + F.pair g M z x) := by
    intro x y z h1 h2
    have h13 := h1.trans h2
    have c3 : ({x, y, z} : Finset Aux).card = 3 :=
      card_eq_three.mpr ⟨x, y, z, h1.ne, h13.ne, h2.ne, rfl⟩
    rw [F.facetSum_face, sum_eq_zero (fun i _ => by rw [h3 _ _ c3, smul_zero]), zero_add]
    have ex : ({x, y, z} : Finset Aux).erase x = {y, z} := by
      ext u; simp only [mem_erase, mem_insert, mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl)
        · exact ⟨h1.ne', by tauto⟩
        · exact ⟨h13.ne', by tauto⟩
    have ey : ({x, y, z} : Finset Aux).erase y = {x, z} := by
      ext u; simp only [mem_erase, mem_insert, mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl)
        · exact ⟨h1.ne, by tauto⟩
        · exact ⟨h2.ne', by tauto⟩
    have ez : ({x, y, z} : Finset Aux).erase z = {x, y} := by
      ext u; simp only [mem_erase, mem_insert, mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl)
        · exact ⟨h13.ne, by tauto⟩
        · exact ⟨h2.ne, by tauto⟩
    rw [sum_insert (by simp [h1.ne, h13.ne]), sum_insert (by simp [h2.ne]), sum_singleton, ex, ey,
      ez]
    have ix : incidence x {y, z} = 1 := by
      simp [incidence, filter_insert, filter_singleton, h1.not_gt, h13.not_gt]
    have iy : incidence y {x, z} = -1 := by
      simp [incidence, filter_insert, filter_singleton, h1, h2.not_gt]
    have iz : incidence z {x, y} = 1 := by
      simp [incidence, filter_insert, filter_singleton, h13, h2, h1.ne]
    rw [ix, iy, iz]
    unfold pair
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h13.not_gt, pair_comm z x]
    simp only [mul_one, mul_neg, neg_smul, smul_add, smul_neg]
    abel
  have hs : ∀ {x y z : Aux}, x < y → y < z → (facetSum g (F.face M {x, y, z}) = 0 ↔
      F.pair g M x y + F.pair g M y z + F.pair g M z x = 0) := by
    intro x y z h1 h2
    rw [sorted h1 h2]
    rcases neg_one_pow_eq_or ℤ M.card with e | e
    · rw [e, one_smul]
    · rw [e, neg_smul, one_smul, neg_eq_zero]
  have hsym : ∀ {x y : Aux}, x ≠ y → F.pair g M y x = -F.pair g M x y := by
    intro x y h
    unfold pair
    rcases lt_or_gt_of_ne h with h | h
    · rw [ite_eq_right h.not_gt, ite_eq_left h, pair_comm]
    · rw [ite_eq_left h, ite_eq_right h.not_gt, pair_comm, neg_neg]
  have rot : ∀ {x y z : Aux}, ({x, y, z} : Finset Aux) = {y, z, x} := by
    intro x y z; ext; simp only [mem_insert, mem_singleton]; tauto
  have flp : ∀ {x y z : Aux}, ({x, y, z} : Finset Aux) = {y, x, z} := by
    intro x y z; ext; simp only [mem_insert, mem_singleton]; tauto
  rcases lt_or_gt_of_ne hxy with a | a <;> rcases lt_or_gt_of_ne hyz with b | b <;>
    rcases lt_or_gt_of_ne hxz with c | c
  · exact hs a b
  · exact absurd (a.trans b) c.not_gt
  · -- x < z < y
    rw [show ({x, y, z} : Finset Aux) = {x, z, y} by
      ext; simp only [mem_insert, mem_singleton]; tauto, hs c b, hsym hxz.symm, hsym hyz, hsym hxy.symm,
      ← neg_eq_zero]
    constructor <;> intro h <;> rw [← h] <;> abel
  · -- z < x < y
    rw [rot, rot, hs c a]
    constructor <;> intro h <;> rw [← h] <;> abel
  · -- y < x < z
    rw [flp, hs a c, hsym hxy, hsym hxz.symm, hsym hyz.symm, ← neg_eq_zero]
    constructor <;> intro h <;> rw [← h] <;> abel
  · -- y < z < x
    rw [rot, hs b c]
    constructor <;> intro h <;> rw [← h] <;> abel
  · exact absurd (b.trans a) c.not_gt
  · -- z < y < x
    rw [show ({x, y, z} : Finset Aux) = {z, y, x} by
      ext; simp only [mem_insert, mem_singleton]; tauto, hs b a, hsym hyz, hsym hxy, hsym hxz,
      ← neg_eq_zero]
    constructor <;> intro h <;> rw [← h] <;> abel

omit [Fintype V] in
/-- The relation of an edge: it compares the values at two sets of the list. -/
theorem facetSum_edge {U : Finset (Fin s)} {w : Finset Aux} (hw : w.card = 2)
    (h1 : ∀ M' w', w'.card = 1 → g (F.face M' w') = 0) {i j : Fin s} (hij : i ≠ j) (hi : i ∈ U)
    (hj : j ∈ U) (h0 : ∀ k ∈ U, k ≠ i → k ≠ j → g (F.face (U.erase k) w) = 0) :
    facetSum g (F.face U w) = incidence i (U.erase i) • g (F.face (U.erase i) w) +
      incidence j (U.erase j) • g (F.face (U.erase j) w) := by
  rw [F.facetSum_face, sum_eq_zero (s := w) (fun x hx => by
    rw [h1 _ _ (by rw [card_erase_of_mem hx, hw]), smul_zero]), add_zero]
  exact sum_eq_add_of_mem i j hi hj hij fun k hk h => by rw [h0 k hk h.1 h.2, smul_zero]

end Frame

theorem incidence_sq {W : Type} [LinearOrder W] (v : W) (G : Finset W) :
    incidence v G * incidence v G = 1 := by
  unfold incidence
  rcases neg_one_pow_eq_or ℤ (G.filter (· < v)).card with e | e <;> rw [e] <;> norm_num

end HomotopyTypes

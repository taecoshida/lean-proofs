module

public import HomotopyTypes.Words
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# The list of vertex sets

The words of the list are replaced by the sets of positions of their zeros. Consecutive sets differ
by an exchange of one element. The union of two consecutive sets contains no other set of the list
that lies on an edge of the same color.
-/

open Finset

namespace HomotopyTypes

/-- The positions of the zeros of a word of length `s`. -/
def zeros (s : ℕ) (w : Word) : Finset (Fin s) := univ.filter fun k => w[k.1]? = some false

theorem mem_zeros {s : ℕ} {w : Word} {k : Fin s} : k ∈ zeros s w ↔ w[k.1]? = some false := by
  simp [zeros]

theorem zeros_inj {s : ℕ} {v w : Word} (hv : v.length = s) (hw : w.length = s)
    (h : zeros s v = zeros s w) : v = w := by
  apply List.ext_getElem (by omega)
  intro i h1 h2
  have := Finset.ext_iff.mp h ⟨i, by omega⟩
  rw [mem_zeros, mem_zeros] at this
  simp only [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq] at this
  cases hx : v[i] <;> cases hy : w[i] <;> simp_all

theorem zeros_card {s : ℕ} {w : Word} (hw : w.length = s) :
    (zeros s w).card = s - w.count true := by
  subst hw
  have h1 : (zeros w.length w).card = w.count false := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      have : zeros (b :: w).length (b :: w) =
          (if b = false then {0} else ∅) ∪ (zeros w.length w).map (Fin.succEmb _) := by
        ext k
        refine Fin.cases ?_ (fun k => ?_) k
        · cases b <;> simp [mem_zeros, Fin.succ_ne_zero]
        · cases b <;> simp [mem_zeros, Fin.succ_ne_zero]
      rw [this, card_union_of_disjoint]
      · rw [card_map, ih]; cases b <;> simp [add_comm]
      · cases b <;> simp [Fin.succ_ne_zero]
  rw [h1]
  have : w.count false + w.count true = w.length := by
    clear h1
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp <;> omega
  omega

theorem Flip.length {U S : Word} (h : Flip U S) : S.length = U.length := by
  induction h with
  | here => simp
  | there b _ ih => simp [ih]

theorem Flip.zeros {s : ℕ} {U S : Word} (h : Flip U S) (hU : U.length = s) :
    ∃ k ∈ zeros s U, (HomotopyTypes.zeros s U).erase k = HomotopyTypes.zeros s S := by
  induction h generalizing s with
  | here U =>
    subst hU
    refine ⟨⟨0, by simp⟩, by simp [mem_zeros], ?_⟩
    ext ⟨k, hk⟩
    cases k <;> simp [mem_zeros]
  | there b h ih =>
    subst hU
    obtain ⟨⟨k, hk⟩, h1, h2⟩ := ih rfl
    refine ⟨⟨k + 1, by simp; exact hk⟩, by simpa [mem_zeros] using h1, ?_⟩
    ext ⟨i, hi⟩
    cases i with
    | zero => simp [mem_zeros]
    | succ i =>
      have := Finset.ext_iff.mp h2 ⟨i, by simpa using hi⟩
      simpa [mem_zeros] using this

theorem flip_set {U : Word} {k : ℕ} (h : U[k]? = some false) : Flip U (U.set k true) := by
  induction U generalizing k with
  | nil => simp at h
  | cons b U ih =>
    cases k with
    | zero => simp at h; subst h; exact Flip.here U
    | succ k => exact Flip.there b (ih (by simpa using h))

theorem flip_of_zeros {s : ℕ} {U S : Word} (hU : U.length = s) (hS : S.length = s) {k : Fin s}
    (hk : k ∈ zeros s U) (h : (zeros s U).erase k = zeros s S) : Flip U S := by
  have h1 := flip_set (mem_zeros.mp hk)
  have : U.set k.1 true = S := by
    apply zeros_inj (s := s) (by simpa) hS
    rw [← h]
    ext i
    rw [mem_zeros, mem_erase, mem_zeros, List.getElem?_set]
    have hi : k.1 < U.length := by omega
    by_cases hik : k.1 = i.1
    · have : i = k := Fin.ext hik.symm
      simp [hik, this]
    · have : i ≠ k := fun h => hik (congrArg Fin.val h).symm
      simp [hik, this]
  exact this ▸ h1

theorem flip_append (X : Word) {U S : Word} (h : Flip U S) : Flip (X ++ U) (X ++ S) := by
  induction X with
  | nil => exact h
  | cons b X ih => exact Flip.there b ih

theorem Edge.flip {c : Color} {U A B : Word} (h : Edge c U A B) : Flip U A ∧ Flip U B := by
  cases c with
  | junction t z =>
    obtain ⟨t, z, -, -, q, rfl, rfl, rfl⟩ := h
    constructor
    · have := flip_append (List.replicate t true)
        (Flip.here (List.replicate z false ++ true :: false :: q))
      have e : List.replicate (t + 1) true ++ List.replicate z false ++ true :: false :: q =
          List.replicate t true ++ true :: (List.replicate z false ++ true :: false :: q) := by
        rw [List.replicate_succ']; simp [List.append_assoc]
      rw [e]
      simpa [List.replicate_succ, List.append_assoc] using this
    · exact flip_append _ (Flip.there true (Flip.here q))
  | short i =>
    obtain ⟨i, -, q, rfl, rfl, rfl⟩ := h
    constructor
    · exact Flip.here _
    · have := flip_append (List.replicate (i + 1) false) (Flip.here (true :: q))
      simpa [List.replicate_succ', List.append_assoc] using this

theorem junctionA_inj {t z t' z' : ℕ} {q q' : Word} (ht : t % 3 = t' % 3)
    (e : List.replicate (t + 1) true ++ List.replicate z false ++ true :: false :: q =
      List.replicate (t' + 1) true ++ List.replicate z' false ++ true :: false :: q') :
    t = t' ∧ z = z' ∧ q = q' := by
  have e0 : ∀ (t : ℕ) (q : Word), List.replicate (t + 1) true ++ List.replicate 0 false ++
      true :: false :: q = List.replicate (t + 2) true ++ (!true) :: q := by
    intro t q; rw [List.replicate_succ' (n := t + 1)]; simp [List.append_assoc]
  have e1 : ∀ (t z : ℕ) (q : Word), List.replicate (t + 1) true ++ List.replicate (z + 1) false ++
      true :: false :: q = List.replicate (t + 1) true ++ (!true) ::
        (List.replicate z false ++ (!false) :: false :: q) := by
    intro t z q; rw [List.replicate_succ (n := z)]; simp [List.append_assoc]
  cases z with
  | zero =>
    cases z' with
    | zero => rw [e0, e0] at e; obtain ⟨h1, h2⟩ := run_eq e; exact ⟨by omega, rfl, h2⟩
    | succ z' => rw [e0, e1] at e; have := (run_eq e).1; omega
  | succ z =>
    cases z' with
    | zero => rw [e0, e1] at e; have := (run_eq e).1; omega
    | succ z' =>
      rw [e1, e1] at e
      obtain ⟨h1, h2⟩ := run_eq e
      obtain ⟨h3, h4⟩ := run_eq h2
      exact ⟨by omega, by omega, (List.cons.inj h4).2⟩

theorem junctionB_inj {t z t' z' : ℕ} {q q' : Word}
    (e : List.replicate t true ++ List.replicate (z + 1) false ++ true :: true :: q =
      List.replicate t' true ++ List.replicate (z' + 1) false ++ true :: true :: q') :
    t = t' ∧ z = z' ∧ q = q' := by
  have e1 : ∀ (t z : ℕ) (q : Word), List.replicate t true ++ List.replicate (z + 1) false ++
      true :: true :: q = List.replicate t true ++ (!true) ::
        (List.replicate z false ++ (!false) :: true :: q) := by
    intro t z q; rw [List.replicate_succ (n := z)]; simp [List.append_assoc]
  rw [e1, e1] at e
  obtain ⟨h1, h2⟩ := run_eq e
  obtain ⟨h3, h4⟩ := run_eq h2
  exact ⟨h1, h3, (List.cons.inj h4).2⟩

theorem junctionAB_ne {t z t' z' : ℕ} {q q' : Word} (ht : t % 3 = t' % 3)
    (e : List.replicate (t + 1) true ++ List.replicate z false ++ true :: false :: q =
      List.replicate t' true ++ List.replicate (z' + 1) false ++ true :: true :: q') : False := by
  cases z with
  | zero =>
    have e : List.replicate (t + 2) true ++ (!true) :: q = List.replicate t' true ++
        (!true) :: (List.replicate z' false ++ true :: true :: q') := by
      rw [List.replicate_succ' (n := t + 1)]
      simpa [List.replicate_succ (n := z'), List.append_assoc] using e
    have := (run_eq e).1; omega
  | succ z =>
    have e : List.replicate (t + 1) true ++ (!true) ::
        (List.replicate z false ++ true :: false :: q) = List.replicate t' true ++
        (!true) :: (List.replicate z' false ++ true :: true :: q') := by
      simpa [List.replicate_succ (n := z'), List.replicate_succ (n := z),
        List.append_assoc] using e
    have := (run_eq e).1; omega

/-- Two edges of the same color with a common endpoint have the same endpoints. -/
theorem Edge.unique {c : Color} {U A B U' A' B' S : Word} (h : Edge c U A B) (h' : Edge c U' A' B')
    (hS : S = A ∨ S = B) (hS' : S = A' ∨ S = B') : A = A' ∧ B = B' := by
  cases c with
  | junction tc zc =>
    obtain ⟨t, z, ht, hz, q, -, hA, hB⟩ := h
    obtain ⟨t', z', ht', hz', q', -, hA', hB'⟩ := h'
    have hm : t % 3 = t' % 3 := by omega
    have : t = t' ∧ z = z' ∧ q = q' := by
      rcases hS with rfl | rfl <;> rcases hS' with e | e
      · exact junctionA_inj hm (hA ▸ e ▸ hA')
      · exact (junctionAB_ne hm (hA ▸ e ▸ hB')).elim
      · exact (junctionAB_ne hm.symm (hA' ▸ e ▸ hB)).elim
      · exact junctionB_inj (hB ▸ e ▸ hB')
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact ⟨hA.trans hA'.symm, hB.trans hB'.symm⟩
  | short ic =>
    obtain ⟨i, hi, q, -, hA, hB⟩ := h
    obtain ⟨i', hi', q', -, hA', hB'⟩ := h'
    have : i = i' ∧ q = q' := by
      rcases hS with rfl | rfl <;> rcases hS' with e | e
      · rw [hA, hA'] at e
        have e2 := (List.cons.inj e).2
        have := run_eq (b := false) e2
        exact ⟨by omega, this.2⟩
      · rw [hA, hB', List.replicate_succ (n := i')] at e; simp at e
      · rw [hB, hA', List.replicate_succ (n := i)] at e; simp at e
      · rw [hB, hB'] at e
        have := run_eq (b := false) e
        exact ⟨by omega, (List.cons.inj this.2).2⟩
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨hA.trans hA'.symm, hB.trans hB'.symm⟩

/-- The combinatorial input of the construction: a list of `N` sets with colored edges. The edge
before the set `S u` has color `col u`, and the edge after it has color `col (u + 1)`. -/
structure Layout (s k N : ℕ) where
  /-- The sets. -/
  S : ℕ → Finset (Fin s)
  /-- The colors of the edges. -/
  col : ℕ → Color
  card_eq : ∀ u < N, (S u).card = k
  inj : ∀ u < N, ∀ v < N, S u = S v → u = v
  col_ne : ∀ u < N, col u ≠ col (u + 1)
  join : ∀ u, u + 1 < N → ∃ (V : Finset (Fin s)) (x y : Fin s), x ∈ V ∧ y ∈ V ∧
    V.erase x = S u ∧ V.erase y = S (u + 1) ∧
    ∀ w ∈ V, ∀ v < N, V.erase w = S v → col v = col (u + 1) ∨ col (v + 1) = col (u + 1) →
      v = u ∨ v = u + 1

theorem words_length_ge (j h : ℕ) (h1 : 1 ≤ h) (hj : h < j) :
    (j - 1).choose (h - 1) + (j - 2).choose (h - 1) ≤ (words j h).length := by
  induction j generalizing h with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h1 with rfl | h2
    · rw [words_one (by omega)]; simp
    obtain ⟨h, rfl⟩ : ∃ i, h = i + 2 := ⟨h - 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    rw [words_rec h2 hj, List.length_append, List.length_map, List.length_reverse, List.length_map]
    have i2 := ih (h + 1) (by omega) (by omega)
    simp only [show j + 2 + 1 - 1 = j + 2 by omega, show h + 2 - 1 = h + 1 by omega,
      show j + 2 + 1 - 2 = j + 1 by omega, show j + 2 - 1 = j + 1 by omega,
      show j + 2 - 2 = j by omega, show h + 1 - 1 = h by omega] at *
    rcases Nat.eq_or_lt_of_le (show h + 2 ≤ j + 2 by omega) with e | hlt
    · have : h = j := by omega
      subst this
      rw [words_full]
      simp only [List.length_singleton, Nat.choose_self] at *
      have a1 : (h + 2).choose (h + 1) = h + 2 := Nat.choose_succ_self_right (h + 1)
      have a2 : (h + 1).choose h = h + 1 := Nat.choose_succ_self_right h
      omega
    · have i1 := ih (h + 2) (by omega) hlt
      simp only [show h + 2 - 1 = h + 1 by omega] at i1
      have c1 : (j + 2).choose (h + 1) = (j + 1).choose h + (j + 1).choose (h + 1) :=
        Nat.choose_succ_succ' (j + 1) h
      have c2 := Nat.choose_succ_succ' j h
      omega

/-- The list of words gives a layout with `N` sets if it has at least `N + 2` members. -/
theorem exists_layout {s h N : ℕ} (hh : 2 ≤ h) (hs : h < s) (hN : N + 2 ≤ (words s h).length) :
    Nonempty (Layout s (s - h) N) := by
  classical
  let W := words s h
  let w : ℕ → Word := fun i => W.getD i []
  have hw : ∀ i, i < W.length → w i ∈ W := fun i hi => by
    simp only [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have hmem : ∀ i, i < W.length → (w i).length = s ∧ (w i).count true = h :=
    fun i hi => words_mem hs.le (hw i hi)
  have hinj : ∀ i j, i < W.length → j < W.length → w i = w j → i = j := by
    intro i j hi hj e
    simp only [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some] at e
    exact (List.Nodup.getElem_inj_iff (words_nodup s h (by omega) hs.le)).mp e
  have hedge : ∀ i, i + 1 < W.length →
      ∃ c U, Edge c U (w i) (w (i + 1)) ∨ Edge c U (w (i + 1)) (w i) := by
    intro i hi
    have := List.isChain_iff_getElem.mp (consecutive_edge hh hs) i hi
    simpa only [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (show i < W.length by omega), Option.getD_some] using this
  let col : ℕ → Color := fun i =>
    if hi : i + 1 < W.length then (hedge i hi).choose else Color.short 0
  have hcol : ∀ i, i + 1 < W.length →
      ∃ U A B, Edge (col i) U A B ∧ (w i = A ∧ w (i + 1) = B ∨ w i = B ∧ w (i + 1) = A) := by
    intro i hi
    simp only [col]
    rw [dite_eq_left hi]
    obtain ⟨U, e | e⟩ := (hedge i hi).choose_spec
    · exact ⟨U, _, _, e, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨U, _, _, e, Or.inr ⟨rfl, rfl⟩⟩
  have hN' : N + 2 ≤ W.length := hN
  refine ⟨{ S := fun u => zeros s (w (u + 1)), col := col, card_eq := ?_, inj := ?_,
            col_ne := ?_, join := ?_ }⟩
  · intro u hu
    rw [zeros_card (hmem _ (by omega)).1, (hmem _ (by omega)).2]
  · intro u hu v hv e
    have := hinj _ _ (by omega) (by omega)
      (zeros_inj (hmem (u + 1) (by omega)).1 (hmem (v + 1) (by omega)).1 e)
    omega
  · intro u hu e
    obtain ⟨U, A, B, h1, h2⟩ := hcol u (by omega)
    obtain ⟨U', A', B', h1', h2'⟩ := hcol (u + 1) (by omega)
    rw [e] at h1
    have := Edge.unique (S := w (u + 1)) h1 h1' (by tauto) (by tauto)
    have h3 := hinj u (u + 1 + 1) (by omega) (by omega)
    have h4 := hinj u (u + 1) (by omega) (by omega)
    obtain ⟨rfl, rfl⟩ := this
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2' with ⟨a', b'⟩ | ⟨a', b'⟩
    · have := h4 (a.trans a'.symm); omega
    · have := h3 (a.trans b'.symm); omega
    · have := h3 (a.trans b'.symm); omega
    · have := h4 (a.trans a'.symm); omega
  · intro u hu
    obtain ⟨U, A, B, h1, h2⟩ := hcol (u + 1) (by omega)
    have lA : A.length = s := by
      rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
      · rw [← a]; exact (hmem _ (by omega)).1
      · rw [← b]; exact (hmem _ (by omega)).1
    have lU : U.length = s := by rw [← lA, h1.flip.1.length]
    have hf : ∀ i, i = u + 1 ∨ i = u + 1 + 1 → Flip U (w i) := by
      rintro i (rfl | rfl)
      · rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a]; exact h1.flip.1
        · rw [a]; exact h1.flip.2
      · rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
        · rw [b]; exact h1.flip.2
        · rw [b]; exact h1.flip.1
    obtain ⟨x, hx, ex⟩ := (hf _ (Or.inl rfl)).zeros lU
    obtain ⟨y, hy, ey⟩ := (hf _ (Or.inr rfl)).zeros lU
    refine ⟨zeros s U, x, y, hx, hy, ex, ey, ?_⟩
    intro z hz v hv e hc
    have hfl := flip_of_zeros lU (hmem (v + 1) (by omega)).1 hz e
    have hend : ∃ U' A' B', Edge (col (u + 1)) U' A' B' ∧ (w (v + 1) = A' ∨ w (v + 1) = B') := by
      rcases hc with hc | hc
      · obtain ⟨U', A', B', h3, h4⟩ := hcol v (by omega)
        exact ⟨U', A', B', hc ▸ h3, by tauto⟩
      · obtain ⟨U', A', B', h3, h4⟩ := hcol (v + 1) (by omega)
        exact ⟨U', A', B', hc ▸ h3, by tauto⟩
    obtain ⟨U', A', B', h3, h4⟩ := hend
    have h5 := separation h1 h3 h4 hfl
    have i1 := hinj (v + 1) (u + 1) (by omega) (by omega)
    have i2 := hinj (v + 1) (u + 1 + 1) (by omega) (by omega)
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h5 with h5 | h5
    · have := i1 (h5.trans a.symm); omega
    · have := i2 (h5.trans b.symm); omega
    · have := i2 (h5.trans b.symm); omega
    · have := i1 (h5.trans a.symm); omega

end HomotopyTypes

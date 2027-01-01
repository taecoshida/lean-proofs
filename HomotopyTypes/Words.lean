module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Tactic

@[expose] public section

/-!
# The list of words of constant weight

Section 3 of the paper (version 2). A word is stored with its last letter first, so that the runs at the end of
a word are visible at the head of the list. `words j h` lists words of length `j` and weight `h`.
Consecutive words form edges, and the edges get eight colors. The separation theorem says that an
endpoint of an edge which contains the intersection of another edge of the same color is an
endpoint of that other edge.
-/

namespace HomotopyTypes

open List

/-- A word, last letter first. -/
abbrev Word := List Bool

/-- The list `P(j, h)` of the paper. -/
def words : ℕ → ℕ → List Word
  | 0, _ => [[]]
  | j + 1, h =>
    if h = 0 then [replicate (j + 1) false]
    else if j + 1 ≤ h then [replicate (j + 1) true]
    else if h = 1 then [true :: replicate j false, replicate j false ++ [true]]
    else (words j h).map (· ++ [false]) ++ ((words j (h - 1)).map (· ++ [true])).reverse

theorem words_full (j : ℕ) : words j j = [replicate j true] := by
  cases j with
  | zero => rfl
  | succ j => simp [words]

theorem words_one {j : ℕ} (hj : 1 ≤ j) :
    words (j + 1) 1 = [true :: replicate j false, replicate j false ++ [true]] := by
  rw [words]
  simp only [one_ne_zero, ite_false, ite_true]
  rw [ite_eq_right (by omega)]

theorem words_rec {j h : ℕ} (h2 : 2 ≤ h) (hj : h < j + 1) :
    words (j + 1) h =
      (words j h).map (· ++ [false]) ++ ((words j (h - 1)).map (· ++ [true])).reverse := by
  rw [words, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The first and the last word. -/
theorem ends (z h : ℕ) :
    (words (h + 1 + (z + 1)) (h + 1)).head? = some (replicate (h + 1) true ++ replicate (z + 1) false)
    ∧ (words (h + 1 + (z + 1)) (h + 1)).getLast? =
      some (replicate h true ++ replicate (z + 1) false ++ [true]) := by
  induction h generalizing z with
  | zero =>
    rw [show 0 + 1 + (z + 1) = (z + 1) + 1 by omega, words_one (by omega)]
    simp
  | succ h ih =>
    have e : words (h + 1 + 1 + (z + 1)) (h + 1 + 1) =
        (words (h + 1 + (z + 1)) (h + 1 + 1)).map (· ++ [false]) ++
          ((words (h + 1 + (z + 1)) (h + 1)).map (· ++ [true])).reverse := by
      rw [show h + 1 + 1 + (z + 1) = (h + 1 + (z + 1)) + 1 by omega,
        words_rec (by omega) (by omega), Nat.add_sub_cancel]
    have hlen : ∀ k, words (h + 1 + 1 + k) (h + 1 + 1) ≠ [] ∧
        (words (h + 1 + 1 + k) (h + 1 + 1)).head? =
          some (replicate (h + 1 + 1) true ++ replicate k false) := by
      intro k
      induction k with
      | zero => rw [Nat.add_zero, words_full]; simp
      | succ k ihk =>
        have e' : words (h + 1 + 1 + (k + 1)) (h + 1 + 1) =
            (words (h + 1 + 1 + k) (h + 1 + 1)).map (· ++ [false]) ++
              ((words (h + 1 + 1 + k) (h + 1)).map (· ++ [true])).reverse := by
          rw [show h + 1 + 1 + (k + 1) = (h + 1 + 1 + k) + 1 by omega,
            words_rec (by omega) (by omega), Nat.add_sub_cancel]
        constructor
        · rw [e']; simp [ihk.1]
        · rw [e', head?_append_of_ne_nil _ (by simp [ihk.1]), head?_map, ihk.2]
          simp [replicate_succ', append_assoc]
    constructor
    · exact (hlen (z + 1)).2
    · rw [e, getLast?_append, getLast?_reverse, head?_map, (ih z).1]
      simp [append_assoc]

/-! ### Edges -/

/-- `S` arises from `U` by changing one zero to a one. -/
inductive Flip : Word → Word → Prop
  | here (U : Word) : Flip (false :: U) (true :: U)
  | there (b : Bool) {U S : Word} : Flip U S → Flip (b :: U) (b :: S)

/-- A junction edge, with parameters `t`, `z + 1` and the reversed prefix `q`. -/
def Junction (t z : ℕ) (U A B : Word) : Prop :=
  ∃ q, U = replicate t true ++ replicate (z + 1) false ++ true :: false :: q ∧
    A = replicate (t + 1) true ++ replicate z false ++ true :: false :: q ∧
    B = replicate t true ++ replicate (z + 1) false ++ true :: true :: q

/-- A short edge, from a leaf of length `i + 2`, with reversed prefix `true :: q`. -/
def Short (i : ℕ) (U A B : Word) : Prop :=
  ∃ q, U = replicate (i + 2) false ++ true :: q ∧
    A = true :: replicate (i + 1) false ++ true :: q ∧
    B = replicate (i + 1) false ++ true :: true :: q

/-- The eight colors. -/
inductive Color
  | junction (t : Fin 3) (z : Fin 2)
  | short (i : Fin 2)
  deriving DecidableEq, Fintype

/-- `A` and `B` are the endpoints of an edge of color `c`, and `U` is their intersection. -/
def Edge : Color → Word → Word → Word → Prop
  | .junction t z, U, A, B => ∃ t' z' : ℕ, t' % 3 = t.val ∧ z' % 2 = z.val ∧ Junction t' z' U A B
  | .short i, U, A, B => ∃ i' : ℕ, i' % 2 = i.val ∧ Short i' U A B

theorem flip_true {n : ℕ} {U S : Word} (h : Flip (replicate n true ++ U) S) :
    ∃ S', S = replicate n true ++ S' ∧ Flip U S' := by
  induction n generalizing S with
  | zero => exact ⟨S, rfl, h⟩
  | succ n ih =>
    rw [replicate_succ, cons_append] at h
    cases h with
    | there _ h =>
      obtain ⟨S', rfl, h'⟩ := ih h
      exact ⟨S', by simp [replicate_succ], h'⟩

theorem run_eq {b : Bool} {m n : ℕ} {X Y : Word}
    (h : replicate m b ++ (!b) :: X = replicate n b ++ (!b) :: Y) : m = n ∧ X = Y := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simpa using h
    | succ n => rw [replicate_succ] at h; cases b <;> simp at h
  | succ m ih =>
    cases n with
    | zero => rw [replicate_succ] at h; cases b <;> simp at h
    | succ n =>
      rw [replicate_succ, replicate_succ, cons_append, cons_append] at h
      obtain ⟨h1, h2⟩ := ih (cons.inj h).2
      exact ⟨by omega, h2⟩

theorem flip_junction {a b : ℕ} {q q' : Word}
    (h : Flip (replicate a false ++ true :: false :: q)
      (replicate b false ++ true :: true :: q')) : (a = b ∧ q = q') ∨ a = b + 1 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      simp only [replicate_zero, nil_append] at h
      cases h with
      | there _ h => cases h with
        | here => exact Or.inl ⟨rfl, rfl⟩
    | succ b => rw [replicate_succ] at h; simp only [replicate_zero, nil_append, cons_append] at h
                cases h
  | succ a ih =>
    rw [replicate_succ, cons_append] at h
    cases b with
    | zero =>
      simp only [replicate_zero, nil_append] at h
      generalize hr : replicate a false ++ true :: false :: q = R at h
      cases h with
      | here =>
        cases a with
        | zero => right; rfl
        | succ a => rw [replicate_succ] at hr; simp at hr
    | succ b =>
      rw [replicate_succ, cons_append] at h
      cases h with
      | there _ h => rcases ih h with ⟨h1, h2⟩ | h1
                     · exact Or.inl ⟨by omega, h2⟩
                     · exact Or.inr (by omega)

theorem flip_short {a b : ℕ} {q q' : Word}
    (h : Flip (replicate a false ++ true :: q)
      (replicate b false ++ true :: true :: q')) : a = b ∨ (a = b + 1 ∧ q = q') := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact Or.inl rfl
    | succ b => rw [replicate_succ] at h; simp only [replicate_zero, nil_append, cons_append] at h
                cases h
  | succ a ih =>
    rw [replicate_succ, cons_append] at h
    cases b with
    | zero =>
      simp only [replicate_zero, nil_append] at h
      generalize hr : replicate a false ++ true :: q = R at h
      cases h with
      | here =>
        cases a with
        | zero => right; simp at hr; exact ⟨rfl, hr⟩
        | succ a => rw [replicate_succ] at hr; simp at hr
    | succ b =>
      rw [replicate_succ, cons_append] at h
      cases h with
      | there _ h => rcases ih h with h1 | ⟨h1, h2⟩
                     · exact Or.inl (by omega)
                     · exact Or.inr ⟨by omega, h2⟩

/-- The separation theorem (Theorem 3.4 (a) of version 2 of the paper). -/
theorem separation {c : Color} {U A B U' A' B' S : Word} (h : Edge c U A B)
    (h' : Edge c U' A' B') (hS : S = A' ∨ S = B') (hf : Flip U S) : S = A ∨ S = B := by
  cases c with
  | junction tc zc =>
    obtain ⟨t, z, ht, hz, q, rfl, rfl, rfl⟩ := h
    obtain ⟨t', z', ht', hz', q', -, hA, hB⟩ := h'
    rw [append_assoc] at hf
    obtain ⟨S1, hS1, hf1⟩ := flip_true (n := t) hf
    clear hf
    subst hS1
    rename' hf1 => hf
    rw [replicate_succ, cons_append] at hf
    cases hf with
    | here => left; rw [replicate_succ']; simp [append_assoc]
    | there _ hf =>
      rename_i S2
      rcases hS with hS | hS
      · exfalso
        rw [hA] at hS
        cases z' with
        | zero =>
          have e : replicate t true ++ false :: S2 = replicate (t' + 2) true ++ false :: q' := by
            rw [hS, replicate_succ' (n := t' + 1)]; simp [append_assoc]
          have := (run_eq (b := true) e).1
          omega
        | succ z' =>
          have e : replicate t true ++ false :: S2 = replicate (t' + 1) true ++
              false :: (replicate z' false ++ true :: false :: q') := by
            rw [hS, replicate_succ (n := z')]; simp [append_assoc]
          have := (run_eq (b := true) e).1
          omega
      · rw [hB] at hS
        have e : replicate t true ++ false :: S2 = replicate t' true ++
            false :: (replicate z' false ++ true :: true :: q') := by
          rw [hS, replicate_succ (n := z')]; simp [append_assoc]
        obtain ⟨h1, h2⟩ := run_eq (b := true) e
        rw [h2] at hf
        rcases flip_junction hf with ⟨h3, h4⟩ | h3
        · right
          rw [h2, h3, h4, replicate_succ]
          simp [append_assoc]
        · omega
  | short ic =>
    obtain ⟨i, hi, q, rfl, rfl, rfl⟩ := h
    obtain ⟨i', hi', q', -, hA, hB⟩ := h'
    rw [replicate_succ, cons_append] at hf
    cases hf with
    | here => left; simp
    | there _ hf =>
      rename_i S2
      rcases hS with hS | hS
      · rw [hA] at hS; simp at hS
      · rw [hB, replicate_succ, cons_append] at hS
        have h2 := (cons.inj hS).2
        rw [h2] at hf
        rcases flip_short hf with h3 | ⟨h3, h4⟩
        · omega
        · right
          rw [h2, h4, show i' = i by omega, replicate_succ]
          simp

/-! ### Consecutive words are edges -/

/-- Consecutive words of `words j h`, in either order. The first alternative is a short leaf whose
prefix is still empty. -/
def Step (j h : ℕ) (A B : Word) : Prop :=
  (h = 1 ∧ ∃ i, j = i + 2 ∧ ((A = true :: replicate (i + 1) false ∧
      B = replicate (i + 1) false ++ [true]) ∨ (B = true :: replicate (i + 1) false ∧
      A = replicate (i + 1) false ++ [true]))) ∨
    ∃ c U, Edge c U A B ∨ Edge c U B A

theorem Step.symm {j h : ℕ} {A B : Word} (s : Step j h A B) : Step j h B A := by
  rcases s with ⟨h1, i, h2, h3⟩ | ⟨c, U, h⟩
  · exact Or.inl ⟨h1, i, h2, h3.symm⟩
  · exact Or.inr ⟨c, U, h.symm⟩

theorem Edge.append {c : Color} {U A B : Word} (h : Edge c U A B) (w : Word) :
    Edge c (U ++ w) (A ++ w) (B ++ w) := by
  cases c with
  | junction t z =>
    obtain ⟨t', z', h1, h2, q, rfl, rfl, rfl⟩ := h
    exact ⟨t', z', h1, h2, q ++ w, by simp, by simp, by simp⟩
  | short i =>
    obtain ⟨i', h1, q, rfl, rfl, rfl⟩ := h
    exact ⟨i', h1, q ++ w, by simp, by simp, by simp⟩

theorem edge_junction (t z : ℕ) (q : Word) :
    ∃ c U, Edge c U (replicate (t + 1) true ++ replicate z false ++ true :: false :: q)
      (replicate t true ++ replicate (z + 1) false ++ true :: true :: q) :=
  ⟨.junction ⟨t % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨z % 2, Nat.mod_lt _ (by norm_num)⟩, _,
    t, z, rfl, rfl, q, rfl, rfl, rfl⟩

theorem edge_short (i : ℕ) (q : Word) :
    ∃ c U, Edge c U (true :: replicate (i + 1) false ++ true :: q)
      (replicate (i + 1) false ++ true :: true :: q) :=
  ⟨.short ⟨i % 2, Nat.mod_lt _ (by norm_num)⟩, _, i, rfl, q, rfl, rfl, rfl⟩

theorem words_chain (j h : ℕ) (h1 : 1 ≤ h) (hj : h ≤ j) :
    (words j h).IsChain (Step j h) := by
  induction j generalizing h with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · rw [words_full]; exact isChain_singleton _
    rcases Nat.eq_or_lt_of_le h1 with rfl | h2
    · rw [words_one (by omega)]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact isChain_pair.mpr (Or.inl ⟨rfl, i, rfl, Or.inl ⟨rfl, rfl⟩⟩)
    rw [words_rec h2 hj, isChain_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [isChain_map]
      refine (ih h h1 (by omega)).imp fun A B s => ?_
      rcases s with ⟨h3, -⟩ | ⟨c, U, s⟩
      · omega
      · exact Or.inr ⟨c, U ++ [false], s.imp (·.append _) (·.append _)⟩
    · rw [isChain_reverse, isChain_map]
      refine (ih (h - 1) (by omega) (by omega)).imp fun A B s => ?_
      rcases s with ⟨-, i, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨c, U, s⟩
      · obtain ⟨c, U, e⟩ := edge_short i []
        exact Or.inr ⟨c, U, Or.inr (by simpa using e)⟩
      · obtain ⟨c, U, e⟩ := edge_short i []
        exact Or.inr ⟨c, U, Or.inl (by simpa using e)⟩
      · exact Or.inr ⟨c, U ++ [true], (s.imp (·.append _) (·.append _)).symm⟩
    · obtain ⟨t, rfl⟩ : ∃ t, h = t + 2 := ⟨h - 2, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, j = t + 1 + (z + 1) := ⟨j - t - 2, by omega⟩
      have hA : (words (t + 1 + (z + 1)) (t + 2)).getLast? =
          some (replicate (t + 1) true ++ replicate z false ++ [true]) := by
        cases z with
        | zero =>
          rw [show t + 1 + (0 + 1) = t + 2 by omega, words_full]
          simp [replicate_succ']
        | succ z =>
          rw [show t + 1 + (z + 1 + 1) = t + 1 + 1 + (z + 1) by omega]
          exact (ends z (t + 1)).2
      have hB := (ends z t).2
      intro x hx y hy
      rw [getLast?_map, hA] at hx
      rw [head?_reverse, getLast?_map, show t + 2 - 1 = t + 1 by omega, hB] at hy
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
      subst hx hy
      obtain ⟨c, U, e⟩ := edge_junction t z []
      exact Or.inr ⟨c, U, Or.inl (by simpa using e)⟩

/-- For `2 ≤ k < s`, consecutive words of `words s k` are the endpoints of an edge. -/
theorem consecutive_edge {s k : ℕ} (hk : 2 ≤ k) (hs : k < s) :
    (words s k).IsChain fun A B => ∃ c U, Edge c U A B ∨ Edge c U B A :=
  (words_chain s k (by omega) hs.le).imp fun A B h => by
    rcases h with ⟨h1, -⟩ | h
    · omega
    · exact h

/-! ### The number of words -/

theorem words_length (j h : ℕ) (h1 : 1 ≤ h) (hj : h ≤ j) :
    (j - 1).choose (h - 1) ≤ (words j h).length := by
  induction j generalizing h with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · rw [words_full]; simp
    rcases Nat.eq_or_lt_of_le h1 with rfl | h2
    · rw [words_one (by omega)]; simp
    have i1 := ih h h1 (by omega)
    have i2 := ih (h - 1) (by omega) (by omega)
    rw [words_rec h2 hj, length_append, length_map, length_reverse, length_map]
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    obtain ⟨h, rfl⟩ : ∃ i, h = i + 2 := ⟨h - 2, by omega⟩
    simp only [Nat.add_sub_cancel, show h + 2 - 1 = h + 1 by omega] at *
    rw [Nat.choose_succ_succ']
    omega

theorem words_nodup (j h : ℕ) (h1 : 1 ≤ h) (hj : h ≤ j) : (words j h).Nodup := by
  induction j generalizing h with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · rw [words_full]; exact nodup_singleton _
    rcases Nat.eq_or_lt_of_le h1 with rfl | h2
    · rw [words_one (by omega)]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp [replicate_succ]
    rw [words_rec h2 hj, nodup_append]
    refine ⟨(ih h h1 (by omega)).map fun a b e => append_cancel_right e,
      nodup_reverse.mpr ((ih (h - 1) (by omega) (by omega)).map
        fun a b e => append_cancel_right e), ?_⟩
    intro a ha b hb hab
    obtain ⟨x, -, rfl⟩ := mem_map.mp ha
    obtain ⟨y, -, rfl⟩ := mem_map.mp (mem_reverse.mp hb)
    simpa using congrArg getLast? hab

theorem words_mem {j h : ℕ} (hj : h ≤ j) {w : Word} (hw : w ∈ words j h) :
    w.length = j ∧ w.count true = h := by
  induction j generalizing h w with
  | zero => obtain rfl : h = 0 := by omega
            simp [words] at hw; simp [hw]
  | succ j ih =>
    rw [words] at hw
    split_ifs at hw with a1 a2 a3
    · simp only [mem_singleton] at hw; subst hw; simp [a1, count_replicate]
    · simp only [mem_singleton] at hw; subst hw; simp; omega
    · simp only [mem_cons, not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp [a3, count_replicate]
    · rcases mem_append.mp hw with hw | hw
      · obtain ⟨x, hx, rfl⟩ := mem_map.mp hw
        have := ih (by omega) hx
        simp [this.1, this.2]
      · obtain ⟨x, hx, rfl⟩ := mem_map.mp (mem_reverse.mp hw)
        have := ih (by omega) hx
        simp [this.1, this.2]; omega

end HomotopyTypes

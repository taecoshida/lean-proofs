module
public import Solution
@[expose] public section

/-! The colors on the first and last edges differ. This avoids trimming
a position from each block of the track. The layout proof below extends
HomotopyTypes/Layout.lean by retaining these two edges. -/
open List
namespace HomotopyTypes

theorem end_junction {a b t z : ℕ} {U A B tail : Word} (hl : tail.length ≤ 1)
    (h : Junction t z U A B)
    (he : replicate a true ++ replicate (b+1) false ++ tail = A ∨
          replicate a true ++ replicate (b+1) false ++ tail = B) : t+2 = a := by
  have bad : ∀ (v : ℕ) (p : Bool) (r : Word),
      replicate b false ++ tail ≠ replicate v false ++ true :: p :: r := by
    intro v p r e
    have el := congrArg List.length e
    simp at el
    have ev : v < b := by omega
    have ev' : v < (replicate b false).length := by simpa
    have w := congrArg (fun l : Word => l[v]?) e
    simp only [getElem?_append_left ev', getElem?_replicate, ite_eq_left ev,
      getElem?_append_right (show (replicate v false).length ≤ v by simp),
      length_replicate, Nat.sub_self] at w
    simp at w
  obtain ⟨q,-,rfl,rfl⟩ := h
  rw [replicate_succ (n := b), append_assoc, cons_append] at he
  rcases he with e|e
  · cases z with
    | zero =>
      have e' : replicate a true ++ (!true) :: (replicate b false ++ tail) =
          replicate (t+2) true ++ (!true) :: q := by
        rw [replicate_succ' (n := t+1)]; simpa [append_assoc] using e
      exact (run_eq e').1.symm
    | succ z =>
      rw [replicate_succ (n := z),append_assoc,cons_append] at e
      exact (bad z false q (run_eq (b := true) e).2).elim
  · rw [replicate_succ (n := z),append_assoc,cons_append] at e
    exact (bad z true q (run_eq (b := true) e).2).elim

theorem far_colors {a b : ℕ} {c c' : Color} {U A B U' A' B' : Word}
    (e : Edge c U A B) (e' : Edge c' U' A' B')
    (h : replicate (a+2) true ++ replicate (b+1) false = A ∨
         replicate (a+2) true ++ replicate (b+1) false = B)
    (h' : replicate (a+1) true ++ replicate (b+1) false ++ [true] = A' ∨
          replicate (a+1) true ++ replicate (b+1) false ++ [true] = B') : c' ≠ c := by
  rintro rfl
  cases c' with
  | short i =>
    obtain ⟨j,_,q,_,rfl,rfl⟩ := e
    simp [replicate_succ] at h
  | junction u v =>
    obtain ⟨t,z,h1,_,j⟩ := e
    obtain ⟨t',z',h2,_,j'⟩ := e'
    have ht := end_junction (a:=a+2) (b:=b) (tail:=[]) (by simp) j (by simpa using h)
    have ht' := end_junction (a:=a+1) (b:=b) (tail:=[true]) (by simp) j' h'
    omega

theorem full_layout {s h N : ℕ} (hh : 2 ≤ h) (hs : h < s)
    (hN : N + 2 = (words s h).length) :
    ∃ L : Layout s (s-h) N, L.col N ≠ L.col 0 := by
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
  have hN' : N + 2 = W.length := hN
  have hdiff : col N ≠ col 0 := by
    obtain ⟨a,ha⟩ : ∃ a, h = a+2 := ⟨h-2,by omega⟩
    obtain ⟨b,hb⟩ : ∃ b, s = a+2+(b+1) := ⟨s-h-1,by omega⟩
    have hw0 : w 0 = replicate (a+2) true ++ replicate (b+1) false := by
      have eq : W.head? = some (replicate (a+2) true ++ replicate (b+1) false) := by
        unfold W; rw [ha,hb]; exact (ends b (a+1)).1
      unfold w
      rw [getD_eq_getElem?_getD, ← head?_eq_getElem?,eq]; rfl
    have hwN : w (N+1) = replicate (a+1) true ++ replicate (b+1) false ++ [true] := by
      have eq : W.getLast? = some (replicate (a+1) true ++ replicate (b+1) false ++ [true]) := by
        unfold W; rw [ha,hb]; exact (ends b (a+1)).2
      rw [getLast?_eq_getElem?, ← hN',show N+2-1 = N+1 by omega] at eq
      unfold w
      rw [getD_eq_getElem?_getD,eq]; rfl
    obtain ⟨U,A,B,e,he⟩ := hcol 0 (by omega)
    obtain ⟨U',A',B',e',he'⟩ := hcol N (by omega)
    refine far_colors (a:=a) (b:=b) e e' ?_ ?_
    · rw [← hw0]; tauto
    · rw [← hwN]; tauto
  refine ⟨{ S := fun u => zeros s (w (u + 1)), col := col, card_eq := ?_, inj := ?_,
            col_ne := ?_, join := ?_ },hdiff⟩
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

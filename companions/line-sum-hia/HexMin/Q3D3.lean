import HexMin.Q3Check
namespace HexMin

theorem chain_sign {G : Nat → Int} {a b c} (hl : ∀ l ∈ lines27, G l.1 + G l.2.1 + G l.2.2 = 0)
    (hz : ∀ l ∈ lines27, ∀ x ∈ [l.1, l.2.1, l.2.2], bitOf a b c x = false → G x = 0) :
    ∀ (n : Nat) (L : List Nat), L.length = n + 1 → chainOk a b c L = true → ∀ p z, L.head? = some p → L.getLast? = some z →
      G p = (if n % 2 = 0 then 1 else -1) * G z := by
  intro n
  induction n with
  | zero =>
    intro L hL _ p z hp hz'
    match L, hL with
    | [x], _ => simp at hp hz'; subst hp; subst hz'; simp
  | succ n ih =>
    intro L hL hc p z hp hz'
    match L, hL with
    | x :: r :: rest, hL =>
      simp only [List.head?_cons, Option.some.injEq] at hp; subst hp
      simp only [chainOk, Bool.and_eq_true] at hc
      have h2 := ih (r :: rest) (by simpa using hL) hc.2 r z rfl (by simpa [List.getLast?_cons_cons] using hz')
      have h1 : G x = - G r := by
        have hlk := hc.1
        simp only [linkOk, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
          Bool.not_eq_true', bne_iff_ne, List.contains_iff_mem] at hlk
        obtain ⟨l, hlm, ⟨⟨hx, hr⟩, hne⟩, hall⟩ := hlk
        have hs := hl l hlm
        have hzz : ∀ y ∈ [l.1, l.2.1, l.2.2], y = x ∨ y = r ∨ G y = 0 := by
          intro y hy; rcases hall y hy with (h | h) | h
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (hz l hlm y hy h))
        have hd : l.1 ≠ l.2.1 ∧ l.1 ≠ l.2.2 ∧ l.2.1 ≠ l.2.2 := by
          have : (lines27.all fun l => decide (l.1 ≠ l.2.1 ∧ l.1 ≠ l.2.2 ∧ l.2.1 ≠ l.2.2)) = true := by decide
          simpa using (List.all_eq_true.1 this) l hlm
        have e1 := hzz l.1 (by simp); have e2 := hzz l.2.1 (by simp); have e3 := hzz l.2.2 (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hr
        rcases hx with hx | hx | hx <;> rcases hr with hr | hr | hr <;> subst hx <;> first | exact absurd hr.symm hne | (subst hr; grind)
      rw [h1, h2]
      by_cases h : n % 2 = 0
      · rw [ite_eq_left h, ite_eq_right (by omega)]; omega
      · rw [ite_eq_right h, ite_eq_left (by omega)]; omega

/-- index form of the covering statement -/
theorem cover27 (G : Nat → Int) (hl : ∀ l ∈ lines27, G l.1 + G l.2.1 + G l.2.2 = 0) (h0 : ∃ i, i < 27 ∧ G i ≠ 0) :
    ∃ v : List Int, (∀ i, i < 27 → v.getD i 0 ≠ 0 → G i ≠ 0) ∧ (∀ i, i < 27 → (v.getD i 0).natAbs ≤ 2) ∧
      (∀ l ∈ lines27, v.getD l.1 0 + v.getD l.2.1 0 + v.getD l.2.2 0 = 0) ∧ ∃ i, i < 27 ∧ v.getD i 0 ≠ 0 := by
  let B : Nat → Bool := fun i => decide (G i ≠ 0)
  have hB : ∀ l ∈ lines27, n1 (B l.1) (B l.2.1) (B l.2.2) = true := by
    intro l hlm; have := hl l hlm; simp only [n1, B]
    by_cases h1 : G l.1 = 0 <;> by_cases h2 : G l.2.1 = 0 <;> by_cases h3 : G l.2.2 = 0 <;> simp [h1, h2, h3] <;> omega
  let a := mask9 B; let b := mask9 (fun i => B (9+i)); let c := mask9 (fun i => B (18+i))
  have hbit : ∀ i, i < 27 → bitOf a b c i = B i := by
    intro i hi; simp only [bitOf]; split
    · exact mask9_testBit _ _ (by omega)
    · split
      · rw [mask9_testBit _ _ (by omega)]; congr 1; omega
      · rw [mask9_testBit _ _ (by omega)]; congr 1; omega
  have mem : ∀ i j k, (i,j,k) ∈ lines27 → n1 (B i) (B j) (B k) = true := fun i j k h => hB (i,j,k) h
  have ha : a ∈ layerMasks := by
    have := mask9_mem_aux (B 0) (B 1) (B 2) (B 3) (B 4) (B 5) (B 6) (B 7) (B 8)
      (by rw [mem 0 1 2 (by decide), mem 3 4 5 (by decide), mem 6 7 8 (by decide), mem 0 3 6 (by decide), mem 1 4 7 (by decide), mem 2 5 8 (by decide)]; rfl)
    exact List.contains_iff_mem.1 this
  have hb : b ∈ layerMasks := by
    have := mask9_mem_aux (B 9) (B 10) (B 11) (B 12) (B 13) (B 14) (B 15) (B 16) (B 17)
      (by rw [mem 9 10 11 (by decide), mem 12 13 14 (by decide), mem 15 16 17 (by decide), mem 9 12 15 (by decide), mem 10 13 16 (by decide), mem 11 14 17 (by decide)]; rfl)
    exact List.contains_iff_mem.1 this
  have hc : c ∈ layerMasks := by
    have := mask9_mem_aux (B 18) (B 19) (B 20) (B 21) (B 22) (B 23) (B 24) (B 25) (B 26)
      (by rw [mem 18 19 20 (by decide), mem 21 22 23 (by decide), mem 24 25 26 (by decide), mem 18 21 24 (by decide), mem 19 22 25 (by decide), mem 20 23 26 (by decide)]; rfl)
    exact List.contains_iff_mem.1 this
  have hchk := (List.all_eq_true.1 ((List.all_eq_true.1 ((List.all_eq_true.1 cover_check) a ha)) b hb)) c hc
  have hones : ones a b c = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [ones, Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < 9
    · have h3 : n1 (B i) (B (9+i)) (B (18+i)) = true := by
        apply mem
        have : ∀ i, i < 9 → (i, 9+i, 18+i) ∈ lines27 := by decide
        exact this i hi
      rw [mask9_testBit _ _ hi, mask9_testBit _ _ hi, mask9_testBit _ _ hi]
      revert h3; generalize B i = x; generalize B (9+i) = y; generalize B (18+i) = z
      revert x y z; decide
    · have hp : 512 ≤ 2 ^ i := by
        calc 512 = 2 ^ 9 := rfl
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have z : ∀ b : Nat → Bool, (mask9 b).testBit i = false := fun b => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask9_lt b) hp)
      simp only [a, b, c, z]; rfl
  have hne : ¬ (a + b + c = 0) := by
    intro h
    obtain ⟨i, hi, hGi⟩ := h0
    have hb1 := hbit i hi
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    have hc0 : c = 0 := by omega
    rw [ha0, hb0, hc0] at hb1
    have : B i = true := by simp [B, hGi]
    rw [this] at hb1; simp [bitOf] at hb1
  rw [hones] at hchk
  have hcov : covered a b c = true := by
    have e : (a + b + c == 0) = false := by simpa using hne
    rw [e] at hchk; simpa using hchk
  simp only [covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcov
  have idx : ∀ l ∈ lines27, l.1 < 27 ∧ l.2.1 < 27 ∧ l.2.2 < 27 := by decide
  rcases hcov with ⟨⟨x, y, z, v⟩, hm, ⟨hx, hy⟩, hz⟩ | ⟨⟨x, y, z, ch⟩, hm, ⟨hx, hy⟩, hz⟩
  · have hv := (List.all_eq_true.1 circ27_check) _ hm
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨h1, h2⟩, h3⟩ := hv
    refine ⟨v, ?_, fun i hi => (h1 i hi).2, h2, ?_⟩
    · intro i hi hvi
      have e := (h1 i hi).1
      have e1 : bitOf x y z i = true := by rw [← e]; simp only [bne_iff_ne]; exact hvi
      have sub : ∀ {u w : Nat} {j}, u &&& w = u → u.testBit j = true → w.testBit j = true := by
        intro u w j h hu; rw [← h, Nat.testBit_and, Bool.and_eq_true] at hu; exact hu.2
      have e2 : bitOf a b c i = true := by
        simp only [bitOf] at e1 ⊢
        split at e1
        · rw [ite_eq_left (by assumption)]; exact sub hx e1
        · rw [ite_eq_right (by assumption)]; split at e1
          · rw [ite_eq_left (by assumption)]; exact sub hy e1
          · rw [ite_eq_right (by assumption)]; exact sub hz e1
      rw [hbit i hi] at e2; simpa [B] using e2
    · obtain ⟨i, hi, h⟩ := h3; exact ⟨i, hi, by simpa using h⟩
  · -- odd chain: impossible
    exfalso
    simp only at hx hy hz; subst hx hy hz
    have hv := (List.all_eq_true.1 odd_check) _ hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hv
    match ch, h3 with
    | p :: rest, _ =>
      have hlast : (p :: rest).getLast? = some p := by rw [← h4]; rfl
      have := chain_sign (G := G) (a := a) (b := b) (c := c) hl
        (by intro l hlm t ht hbt
            have hi : t < 27 := by
              have := idx l hlm; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; omega
            rw [hbit t hi] at hbt; simpa [B] using hbt)
        rest.length (p :: rest) (by simp) h1 p p rfl hlast
      rw [ite_eq_right (by simp at h2; omega)] at this
      have h7 : B p = true := by rw [← hbit p h6]; exact h5
      have h8 : G p ≠ 0 := by simpa [B] using h7
      omega

def ix (x : Pt 3 3) : Nat := 9 * (x 0).val + 3 * (x 1).val + (x 2).val

/-- H ≤ 2 m for every circuit of A_{3,3} -/
theorem q3d3_ratio_le_two {g : Arr 3 3} (hg : IsCircuit g) {H m} (hH : HasMax g H) (hm : HasMin g m) : H ≤ 2 * m := by
  let mk : Nat → Pt 3 3 := fun i k =>
    if k = 0 then ⟨i / 9 % 3, by omega⟩ else if k = 1 then ⟨i / 3 % 3, by omega⟩ else ⟨i % 3, by omega⟩
  have hmk : ∀ x, mk (ix x) = x := by
    intro x; funext k; have := (x 0).isLt; have := (x 1).isLt; have := (x 2).isLt
    match k with
    | 0 => apply Fin.ext; show (9 * (x 0).val + 3 * (x 1).val + (x 2).val) / 9 % 3 = (x 0).val; omega
    | 1 => apply Fin.ext; show (9 * (x 0).val + 3 * (x 1).val + (x 2).val) / 3 % 3 = (x 1).val; omega
    | 2 => apply Fin.ext; show (9 * (x 0).val + 3 * (x 1).val + (x 2).val) % 3 = (x 2).val; omega
  have hix : ∀ x, ix x < 27 := by intro x; unfold ix; omega
  -- line sums over index triples, for an arbitrary array
  have conv : ∀ (F : Nat → Int) (x : Pt 3 3),
      (lineSum (fun x => F (ix x)) 0 x = F (3 * (x 1).val + (x 2).val) + F (9 + 3 * (x 1).val + (x 2).val) + F (18 + 3 * (x 1).val + (x 2).val)) ∧
      (lineSum (fun x => F (ix x)) 1 x = F (9 * (x 0).val + (x 2).val) + F (9 * (x 0).val + 3 + (x 2).val) + F (9 * (x 0).val + 6 + (x 2).val)) ∧
      (lineSum (fun x => F (ix x)) 2 x = F (9 * (x 0).val + 3 * (x 1).val) + F (9 * (x 0).val + 3 * (x 1).val + 1) + F (9 * (x 0).val + 3 * (x 1).val + 2)) := by
    intro F x
    refine ⟨?_, ?_, ?_⟩ <;> rw [lineSum_eq] <;> simp [sumN, ix, upd]
  have hgG : ∀ x, g x = (fun i => g (mk i)) (ix x) := by intro x; simp only [hmk]
  let G : Nat → Int := fun i => g (mk i)
  have hgf : g = fun x => G (ix x) := funext hgG
  have hl : ∀ l ∈ lines27, G l.1 + G l.2.1 + G l.2.2 = 0 := by
    intro l hlm
    simp only [lines27, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hlm
    obtain ⟨a, ha, b, hb, h⟩ := hlm
    have hker := hg.1; rw [hgf] at hker
    let x : Pt 3 3 := fun k => if k = 0 then ⟨a, ha⟩ else if k = 1 then ⟨a, ha⟩ else ⟨b, hb⟩
    let y : Pt 3 3 := fun k => if k = 0 then ⟨a, ha⟩ else ⟨b, hb⟩
    rcases h with rfl | rfl | rfl
    · have := hker 0 x; rw [(conv G x).1] at this; simpa [x] using this
    · have := hker 1 x; rw [(conv G x).2.1] at this; simpa [x] using this
    · have := hker 2 y; rw [(conv G y).2.2] at this; simpa [y] using this
  obtain ⟨x0, hx0⟩ := hg.2.1
  obtain ⟨v, h1, h2, h3, i, hi, h4⟩ := cover27 G hl ⟨ix x0, hix x0, by show g (mk (ix x0)) ≠ 0; rwa [hmk]⟩
  let F : Nat → Int := fun i => v.getD i 0
  have hixmk : ix (mk i) = i := by simp [ix, mk]; omega
  apply ratio_bound hg (c := fun x => F (ix x)) ?_ ⟨mk i, by show F (ix (mk i)) ≠ 0; rw [hixmk]; exact h4⟩ ?_ 2 (fun x => h2 _ (hix x)) hH hm
  · intro k x
    have m1 : ∀ a, a < 3 → ∀ b, b < 3 → (3*a+b, 9+3*a+b, 18+3*a+b) ∈ lines27 := fun a ha b hb =>
      (by decide : ∀ a ∈ List.range 3, ∀ b ∈ List.range 3, (3*a+b, 9+3*a+b, 18+3*a+b) ∈ lines27) a (List.mem_range.2 ha) b (List.mem_range.2 hb)
    have m2 : ∀ a, a < 3 → ∀ b, b < 3 → (9*a+b, 9*a+3+b, 9*a+6+b) ∈ lines27 := fun a ha b hb =>
      (by decide : ∀ a ∈ List.range 3, ∀ b ∈ List.range 3, (9*a+b, 9*a+3+b, 9*a+6+b) ∈ lines27) a (List.mem_range.2 ha) b (List.mem_range.2 hb)
    have m3 : ∀ a, a < 3 → ∀ b, b < 3 → (9*a+3*b, 9*a+3*b+1, 9*a+3*b+2) ∈ lines27 := fun a ha b hb =>
      (by decide : ∀ a ∈ List.range 3, ∀ b ∈ List.range 3, (9*a+3*b, 9*a+3*b+1, 9*a+3*b+2) ∈ lines27) a (List.mem_range.2 ha) b (List.mem_range.2 hb)
    match k with
    | 0 => rw [(conv F x).1]; exact h3 _ (m1 _ (x 1).isLt _ (x 2).isLt)
    | 1 => rw [(conv F x).2.1]; exact h3 _ (m2 _ (x 0).isLt _ (x 2).isLt)
    | 2 => rw [(conv F x).2.2]; exact h3 _ (m3 _ (x 0).isLt _ (x 1).isLt)
  · intro x hx; rw [hgG]; exact h1 _ (hix x) hx

theorem no_critical_q3d3 : ¬ ∃ g : Arr 3 3, Critical g := by
  rintro ⟨g, hg, H, m, hH, hm, he⟩
  have := q3d3_ratio_le_two hg hH hm
  have := hm.pos
  simp [rhoNum, rhoDen] at he; omega

end HexMin

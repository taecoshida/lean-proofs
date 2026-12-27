import Magnitude

/-! An explicit list covering the nonzero cells. Erase the two old
markers before adding the 38 new positions. This avoids double counting. -/
namespace HexMin
set_option maxRecDepth 40000
set_option maxHeartbeats 2200000

def Covered (g1 g2 : Fn) (k : Nat) :=
  ∃ l : List (List Nat), l.length ≤ k ∧
    ∀ x y z, g1 x y z ≠ 0 ∨ g2 x y z ≠ 0 → [x,y,z] ∈ l

theorem covered_seed : Covered (tf B1) (tf B2) 56 := by
  refine ⟨B1.map (·.1) ++ B2.map (·.1),by decide +kernel,?_⟩
  intro x y z h
  rcases h with h|h
  · exact List.mem_append_left _ (look_mem h)
  · exact List.mem_append_right _ (look_mem h)

theorem covered_step {n r a b c a' b' c' k : Nat} {g1 g2 : Fn}
    (G : Good n r g1 g2 a b c a' b' c') (hc : Covered g1 g2 k) :
    Covered (ext T1 n a b c a' b' c' g1) (ext T2 n a b c a' b' c' g2) (k+36) := by
  have ca : CodeOk a a' n := ⟨⟨G.ma.1, G.ma.2.1⟩, ⟨G.ma'.1, G.ma'.2.1⟩, G.mne.1⟩
  have cb : CodeOk b b' n := ⟨⟨G.ma.2.2.1, G.ma.2.2.2.1⟩, ⟨G.ma'.2.2.1, G.ma'.2.2.2.1⟩, G.mne.2.1⟩
  have cc : CodeOk c c' n := ⟨⟨G.ma.2.2.2.2.1, G.ma.2.2.2.2.2⟩, ⟨G.ma'.2.2.2.2.1, G.ma'.2.2.2.2.2⟩, G.mne.2.2⟩
  have told := fun x y z => (List.all_eq_true.1 ((List.all_eq_true.1 ((List.all_eq_true.1 T_old) (code a a' n x)
    (List.mem_range.2 (Nat.lt_succ_of_le code_le)))) (code b b' n y) (List.mem_range.2 (Nat.lt_succ_of_le code_le)))) (code c c' n z)
    (List.mem_range.2 (Nat.lt_succ_of_le code_le))
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at told
  -- values on old points
  have old : ∀ x y z, x < n → y < n → z < n →
      look T1 [code a a' n x, code b b' n y, code c c' n z] = (if x = a ∧ y = b ∧ z = c then 1 else 0) ∧
      look T2 [code a a' n x, code b b' n y, code c c' n z] = (if x = a' ∧ y = b' ∧ z = c' then -1 else 0) := by
    intro x y z hx hy hz
    have := (told x y z).1
    simp only [isOld_code hx, isOld_code hy, isOld_code hz, Bool.and_self, Bool.true_eq_false, false_or,
      code_eq2 ca, code_eq2 cb, code_eq2 cc, code_eq3 ca, code_eq3 cb, code_eq3 cc] at this
    exact this
  have new1 : ∀ x y z, ¬ (x < n ∧ y < n ∧ z < n) → g1 x y z = 0 := fun x y z h => Classical.byContradiction fun hh => h (G.bd1 x y z hh)
  have new2 : ∀ x y z, ¬ (x < n ∧ y < n ∧ z < n) → g2 x y z = 0 := fun x y z h => Classical.byContradiction fun hh => h (G.bd2 x y z hh)
  have bdT : ∀ T, bdOk 6 T = true → ∀ x y z, look T [code a a' n x, code b b' n y, code c c' n z] ≠ 0 →
      code a a' n x < 6 ∧ code b b' n y < 6 ∧ code c c' n z < 6 := fun T hT x y z h => bdOk_bd hT h
  -- old support is contained in the old support without the two markers
  have sup : ∀ x y z, x < n → y < n → z < n →
      (ext T1 n a b c a' b' c' g1 x y z ≠ 0 ∨ ext T2 n a b c a' b' c' g2 x y z ≠ 0) →
      (g1 x y z ≠ 0 ∨ g2 x y z ≠ 0) ∧ ¬ (x = a ∧ y = b ∧ z = c) ∧ ¬ (x = a' ∧ y = b' ∧ z = c') := by
    intro x y z hx hy hz h
    have o := old x y z hx hy hz
    simp only [ext, o.1, o.2] at h
    by_cases h1 : x = a ∧ y = b ∧ z = c
    · obtain ⟨rfl, rfl, rfl⟩ := h1
      have d := G.dj x y z; have t := G.t1; have e := G.mne
      simp only [and_self, ite_true, e.1, false_and, ite_false] at h
      omega
    · by_cases h2 : x = a' ∧ y = b' ∧ z = c'
      · obtain ⟨rfl, rfl, rfl⟩ := h2
        have d := G.dj x y z; have t := G.t2; have e := G.mne
        simp only [and_self, ite_true, e.1.symm, false_and, ite_false] at h
        omega
      · rw [ite_eq_right h1, ite_eq_right h2] at h
        exact ⟨by omega, h1, h2⟩

  obtain ⟨l,hl,hcov⟩ := hc
  let lift : List Nat → List Nat
    | [x,y,z] => [val a a' n x,val b b' n y,val c c' n z]
    | _ => []
  have h1 := hcov a b c (Or.inl (by rw [G.t1]; decide))
  have h2 := hcov a' b' c' (Or.inr (by rw [G.t2]; decide))
  have hn : [a',b',c'] ≠ [a,b,c] := by simp; intro he; exact absurd he G.mne.1.symm
  have h3 := (List.mem_erase_of_ne hn).mpr h2
  refine ⟨((l.erase [a,b,c]).erase [a',b',c']) ++ newPts.map lift,?_,?_⟩
  · rw [List.length_append,List.length_map,List.length_erase_of_mem h3,List.length_erase_of_mem h1,
      show newPts.length = 38 by decide +kernel]
    have hp : 0 < ((l.erase [a,b,c])).length := List.length_pos_of_mem h3
    rw [List.length_erase_of_mem h1] at hp
    omega
  intro x y z he
  by_cases ho : x < n ∧ y < n ∧ z < n
  · obtain ⟨hs,ha,hb⟩ := sup x y z ho.1 ho.2.1 ho.2.2 he
    apply List.mem_append_left
    have h4 : [x,y,z] ≠ [a,b,c] := by simpa using ha
    have h5 : [x,y,z] ≠ [a',b',c'] := by simpa using hb
    exact (List.mem_erase_of_ne h5).mpr ((List.mem_erase_of_ne h4).mpr (hcov x y z hs))
  · apply List.mem_append_right
    have hn : ¬ (x < n ∧ y < n ∧ z < n) := ho
    have hm : code a a' n x < 6 ∧ code b b' n y < 6 ∧ code c c' n z < 6 ∧
        [code a a' n x, code b b' n y, code c c' n z] ∈ newPts := by
      have hany : ([code a a' n x, code b b' n y, code c c' n z].any (4 ≤ ·)) = true := by
        simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
        by_cases hx : x < n
        · by_cases hy : y < n
          · exact .inr (.inr (code_new cc (by omega)))
          · exact .inr (.inl (code_new cb (by omega)))
        · exact .inl (code_new ca (by omega))
      rcases he with hh | hh
      · simp only [ext, new1 x y z hn, Int.zero_add] at hh
        have := bdT T1 T_bd.1 x y z hh
        exact ⟨this.1, this.2.1, this.2.2, List.mem_filter.2 ⟨List.mem_append_left _ (look_mem hh), hany⟩⟩
      · simp only [ext, new2 x y z hn, Int.zero_add] at hh
        have := bdT T2 T_bd.2 x y z hh
        exact ⟨this.1, this.2.1, this.2.2, List.mem_filter.2 ⟨List.mem_append_right _ (look_mem hh), hany⟩⟩

    refine List.mem_map.mpr ⟨_,hm.2.2.2,?_⟩
    have := hm.1; have := hm.2.1; have := hm.2.2.1
    simp only [lift,val_code (by omega : code a a' n x ≠ 6),val_code (by omega : code b b' n y ≠ 6),
      val_code (by omega : code c c' n z ≠ 6)]

theorem covered_family (k : Nat) :
    ∃ g1 g2 a b c a' b' c', Good (2*(k+2)+1) (k+2) g1 g2 a b c a' b' c' ∧
      Covered g1 g2 (56+36*k) := by
  induction k with
  | zero => exact ⟨_,_,_,_,_,_,_,_,base_good,covered_seed⟩
  | succ k ih =>
    obtain ⟨_,_,_,_,_,_,_,_,G,hc⟩ := ih
    rw [show 56+36*(k+1)=56+36*k+36 by omega]
    exact ⟨_,_,_,_,_,_,_,_,step_good G,covered_step G hc⟩

theorem compact_pair {q r : Nat} (hr : 2 ≤ r) (hq : 2*r+1 ≤ q) :
    ∃ (g : Arr 3 q) (l : List (List Nat)), ExactPair g r (r+1) ∧ l.length ≤ 36*r-16 ∧
       ∀ x, g x ≠ 0 → [(x 0).val,(x 1).val,(x 2).val] ∈ l := by
  obtain ⟨U,V,a,b,c,d,e,f,G,H⟩ := covered_family (r-2)
  rw [show r-2+2=r by omega] at G
  have D : Duo (2*r+1) r (r+1) U V a b c d e f :=
    ⟨G.bd1,G.bd2,G.v1,G.v2,G.dj,G.s1,by simpa using G.s2,Or.inl G.t1,G.t2,G.rigid⟩
  obtain ⟨g,hg,h⟩ := D.result (by omega) (by omega) (by simp [Nat.Coprime]) hq
  obtain ⟨l,hl,hs⟩ := H
  exact ⟨g,l,hg,by omega,fun x hx => hs _ _ _ (h x hx)⟩

end HexMin
#print axioms HexMin.compact_pair

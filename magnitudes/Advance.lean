import Eliminate

/-! Step I simultaneously raises both parameters. -/
namespace HexMin
set_option maxRecDepth 40000
set_option maxHeartbeats 2200000
variable {n : Nat} {a b c a' b' c' : Nat}
variable {r s : Nat} {g1 g2 : Fn}
theorem advance (G : Advance n r s g1 g2 a b c a' b' c') :
    Advance (n+2) (r+1) (s+1) (ext T1 n a b c a' b' c' g1)
      (ext T2 n a b c a' b' c' g2) a b n a' b' (n+1) := by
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
  have bdN : ∀ T, bdOk 6 T = true → ∀ g : Fn, (∀ x y z, g x y z ≠ 0 → x < n ∧ y < n ∧ z < n) → ∀ x y z,
      ext T n a b c a' b' c' g x y z ≠ 0 → x < n+2 ∧ y < n+2 ∧ z < n+2 := by
    intro T hT g hg x y z h
    by_cases h0 : g x y z = 0
    · have := bdT T hT x y z (by intro h2; apply h; simp only [ext, h0, h2]; rfl)
      exact ⟨code_lt ca (by omega), code_lt cb (by omega), code_lt cc (by omega)⟩
    · have := hg x y z h0; omega
  have hls := fun p r (hp : p < 7) (hr : r < 7) => (List.all_eq_true.1 ((List.all_eq_true.1 T_ls) p (List.mem_range.2 hp))) r (List.mem_range.2 hr)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hls
  -- old support is contained in the old support without the two markers
  have sup : ∀ x y z, x < n → y < n → z < n →
      (ext T1 n a b c a' b' c' g1 x y z ≠ 0 ∨ ext T2 n a b c a' b' c' g2 x y z ≠ 0) →
      (g1 x y z ≠ 0 ∨ g2 x y z ≠ 0) ∧ ¬ (x = a ∧ y = b ∧ z = c) ∧ ¬ (x = a' ∧ y = b' ∧ z = c') := by
    intro x y z hx hy hz h
    have o := old x y z hx hy hz
    simp only [ext, o.1, o.2] at h
    by_cases h1 : x = a ∧ y = b ∧ z = c
    · obtain ⟨rfl, rfl, rfl⟩ := h1
      have d := G.dj x y z; have t := G.sign; have e := G.mne
      simp only [and_self, ite_true, e.1, false_and, ite_false] at h
      omega
    · by_cases h2 : x = a' ∧ y = b' ∧ z = c'
      · obtain ⟨rfl, rfl, rfl⟩ := h2
        have d := G.dj x y z; have t := G.t2; have e := G.mne
        simp only [and_self, ite_true, e.1.symm, false_and, ite_false] at h
        omega
      · rw [ite_eq_right h1, ite_eq_right h2] at h
        exact ⟨by omega, h1, h2⟩
  have cn4 : code c c' n n = 4 := by have := cc.h1; have := cc.h2; unfold code; grind
  have cn5 : code c c' n (n+1) = 5 := by have := cc.h1; have := cc.h2; unfold code; grind
  have sg : ext T1 n a b c a' b' c' g1 a b n = -1 := by
    show g1 a b n + look T1 [code a a' n a, code b b' n b, code c c' n n] = -1
    rw [new1 a b n (by omega), (code_eq2 ca).2 rfl, (code_eq2 cb).2 rfl, cn4]; decide +kernel
  refine ⟨⟨bdN T1 T_bd.1 g1 G.bd1, bdN T2 T_bd.2 g2 G.bd2, ?_, ?_, ?_, ?_, ?_, Or.inl sg, ?_, ?_⟩,
    by have := G.ma; omega, by have := G.ma'; omega, ⟨G.mne.1, G.mne.2.1, by omega⟩,sg⟩
  · -- values of class 1
    intro x y z
    by_cases h : x < n ∧ y < n ∧ z < n
    · have o := (old x y z h.1 h.2.1 h.2.2).1
      simp only [ext, o]; split
      · rename_i hh; obtain ⟨rfl, rfl, rfl⟩ := hh; have := G.sign; omega
      · have := G.v1 x y z; omega
    · simp only [ext, new1 x y z h, Int.zero_add]; exact bdOk_val T_bd.1 _
  · intro x y z
    by_cases h : x < n ∧ y < n ∧ z < n
    · have o := (old x y z h.1 h.2.1 h.2.2).2
      simp only [ext, o]; split
      · rename_i hh; obtain ⟨rfl, rfl, rfl⟩ := hh; have := G.t2; omega
      · have := G.v2 x y z; omega
    · simp only [ext, new2 x y z h, Int.zero_add]; exact bdOk_val T_bd.2 _
  · intro x y z
    by_cases h : x < n ∧ y < n ∧ z < n
    · have o := old x y z h.1 h.2.1 h.2.2
      have d := G.dj x y z
      simp only [ext, o.1, o.2]
      by_cases h1 : x = a ∧ y = b ∧ z = c
      · obtain ⟨rfl, rfl, rfl⟩ := h1; have := G.sign; simp only [and_self, ite_true]; omega
      · by_cases h2 : x = a' ∧ y = b' ∧ z = c'
        · obtain ⟨rfl, rfl, rfl⟩ := h2; have := G.t2; simp only [and_self, ite_true]; omega
        · rw [ite_eq_right h1, ite_eq_right h2]; omega
    · simp only [ext, new1 x y z h, new2 x y z h, Int.zero_add]; exact (told x y z).2
  · have := ls_step ca cb cc (e := 1) G.bd1 G.s1 T_bd.1 (fun p r hp hr => ⟨(hls p r hp hr).1.1.1.1.1, (hls p r hp hr).1.1.1.1.2, (hls p r hp hr).1.1.1.2⟩)
    have e : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
    rw [e]; exact this
  · have := ls_step ca cb cc (e := -1) G.bd2 G.s2 T_bd.2 (fun p r hp hr => ⟨(hls p r hp hr).1.1.2, (hls p r hp hr).1.2, (hls p r hp hr).2⟩)
    have e : -((s+1 : Nat) : Int) = -(s:Int) + -1 := by omega
    rw [e]; exact this
  · show g2 a' b' (n+1) + look T2 [code a a' n a', code b b' n b', code c c' n (n+1)] = 1
    rw [new2 a' b' (n+1) (by omega), (code_eq3 ca).2 rfl, (code_eq3 cb).2 rfl, cn5]; decide +kernel
  · -- rigidity
    intro h hs hX hY hZ h1 h2
    have hnz := clearNew ca cb cc h (fun x y z hn he => by
      simpa only [ext,addPart,new1 x y z hn,new2 x y z hn,Int.zero_add] using hs x y z he)
      hX hY hZ h1 h2
    -- what remains lives on old points
    apply G.rigid h
    · intro x y z hne
      by_cases hn : x < n ∧ y < n ∧ z < n
      · exact (sup x y z hn.1 hn.2.1 hn.2.2 (hs x y z hne)).1
      · exact absurd (hnz x y z hn) hne
    · intro y z hsp; rw [← hX y z hsp]; exact (sumN_ext (by omega) (fun x hx => hnz x y z (by omega))).symm
    · intro x z hsp; rw [← hY x z hsp]; exact (sumN_ext (by omega) (fun y hy => hnz x y z (by omega))).symm
    · intro x y hsp; rw [← hZ x y hsp]; exact (sumN_ext (by omega) (fun z hz => hnz x y z (by omega))).symm
    · apply Classical.byContradiction; intro hne
      exact (sup a b c G.ma.2.1 G.ma.2.2.2.1 G.ma.2.2.2.2.2 (hs _ _ _ hne)).2.1 ⟨rfl, rfl, rfl⟩
    · apply Classical.byContradiction; intro hne
      exact (sup a' b' c' G.ma'.2.1 G.ma'.2.2.2.1 G.ma'.2.2.2.2.2 (hs _ _ _ hne)).2.2 ⟨rfl, rfl, rfl⟩

theorem Both.step {r s} (H : Both r s) : Both (r+1) (s+1) := by
  obtain ⟨U,V,a,b,c,d,e,f,i,j,k,G,ci,cj,ck,hv⟩ := H
  let n := r+s
  unfold Both
  rw [show r+1+(s+1) = r+s+2 by omega]
  refine ⟨_,_,_,_,_,_,_,_,i,j,k,advance G,?_,?_,?_,?_⟩
  · exact ⟨⟨ci.h1.1,by have := ci.h1; omega⟩,⟨ci.h2.1,by have := ci.h2; omega⟩,ci.h3⟩
  · exact ⟨⟨cj.h1.1,by have := cj.h1; omega⟩,⟨cj.h2.1,by have := cj.h2; omega⟩,cj.h3⟩
  · have := ck.h1; have := ck.h2; exact ⟨by omega,by omega,by omega⟩
  · have ca : CodeOk a d n := ⟨⟨G.ma.1,G.ma.2.1⟩,ci.h2,G.mne.1⟩
    have cb : CodeOk b e n := ⟨⟨G.ma.2.2.1,G.ma.2.2.2.1⟩,cj.h2,G.mne.2.1⟩
    have cc : CodeOk c f n := ⟨G.ma.2.2.2.2,ck.h2,G.mne.2.2⟩
    have ho := (List.all_eq_true.1 ((List.all_eq_true.1 ((List.all_eq_true.1 T_old) (code a d n i)
      (List.mem_range.2 (Nat.lt_succ_of_le code_le)))) (code b e n j) (List.mem_range.2 (Nat.lt_succ_of_le code_le)))) (code c f n k)
      (List.mem_range.2 (Nat.lt_succ_of_le code_le))
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at ho
    have h := ho.1
    have hi : i < n := ci.h1.2
    have hj : j < n := cj.h1.2
    have hk : k < n := ck.h1.2
    simp only [isOld_code hi,isOld_code hj,isOld_code hk,Bool.and_self,
      Bool.true_eq_false,false_or,code_eq3 ca,ci.h3,false_and,ite_false] at h
    unfold ext; dsimp only [n] at h; rw [hv,h.2]; rfl

end HexMin
#print axioms HexMin.Both.step

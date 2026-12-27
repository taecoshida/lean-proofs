import Eliminate

/-! Step II changes only the larger parameter by two. The old marker
in the first class can lie on the distinguished lines. -/
namespace HexMin
set_option maxRecDepth 40000
set_option maxHeartbeats 2200000

theorem LineSums.pad {n v g} (h : LineSums n v g)
    (hb : ∀ x y z, g x y z ≠ 0 → x < n ∧ y < n ∧ z < n) : LineSums (n+2) v g := by
  constructor
  · intro y z; rw [sumN_ext (by omega : n ≤ n+2) (fun x hx => by
      apply Classical.byContradiction; intro he; have := hb x y z he; omega),h.X]
  · intro x z; rw [sumN_ext (by omega : n ≤ n+2) (fun y hy => by
      apply Classical.byContradiction; intro he; have := hb x y z he; omega),h.Y]
  · intro x y; rw [sumN_ext (by omega : n ≤ n+2) (fun z hz => by
      apply Classical.byContradiction; intro he; have := hb x y z he; omega),h.Z]

theorem raiseSecond {n r s : Nat} {U V : Fn} {i j k a b c a' b' c' : Nat}
    (G : Duo n r s U V i j k a' b' c')
    (E : Extra n V a' b' c' a b c) :
    ∃ W, Duo (n+2) r (s+2) U W i j k a' b' (n+1) ∧ Extra (n+2) W a' b' (n+1) a b n := by
  obtain ⟨ca,cb,cc,ht⟩ := E
  let A := addPart T1 n a b c a' b' c'
  let B := addPart T2 n a b c a' b' c'
  let W : Fn := fun x y z => V x y z - A x y z + B x y z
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
  have new1 : ∀ x y z, ¬ (x < n ∧ y < n ∧ z < n) → U x y z = 0 := fun x y z h => Classical.byContradiction fun hh => h (G.bd1 x y z hh)
  have new2 : ∀ x y z, ¬ (x < n ∧ y < n ∧ z < n) → V x y z = 0 := fun x y z h => Classical.byContradiction fun hh => h (G.bd2 x y z hh)
  have bdT : ∀ T, bdOk 6 T = true → ∀ x y z, look T [code a a' n x, code b b' n y, code c c' n z] ≠ 0 →
      code a a' n x < 6 ∧ code b b' n y < 6 ∧ code c c' n z < 6 := fun T hT x y z h => bdOk_bd hT h
  have hls := fun p r (hp : p < 7) (hr : r < 7) => (List.all_eq_true.1 ((List.all_eq_true.1 T_ls) p (List.mem_range.2 hp))) r (List.mem_range.2 hr)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hls
  have cn4 : code c c' n n = 4 := by have := cc.h1; have := cc.h2; unfold code; grind
  have cn5 : code c c' n (n+1) = 5 := by have := cc.h1; have := cc.h2; unfold code; grind

  have za : A a b n = -1 ∧ B a b n = 0 := by
    unfold A B addPart; rw [(code_eq2 ca).2 rfl,(code_eq2 cb).2 rfl,cn4]; decide +kernel
  have zb : A a' b' (n+1) = 0 ∧ B a' b' (n+1) = 1 := by
    unfold A B addPart; rw [(code_eq3 ca).2 rfl,(code_eq3 cb).2 rfl,cn5]; decide +kernel
  have va : W a b n = 1 := by unfold W; rw [za.1,za.2,new2 _ _ _ (by omega)]; decide
  have vb : W a' b' (n+1) = 1 := by unfold W; rw [zb.1,zb.2,new2 _ _ _ (by omega)]; decide
  have ho : ∀ x y z, x < n → y < n → z < n →
      A x y z = (if x = a ∧ y = b ∧ z = c then 1 else 0) ∧
      B x y z = (if x = a' ∧ y = b' ∧ z = c' then -1 else 0) := old
  have ea : A a b c = 1 := by simpa using (ho _ _ _ ca.h1.2 cb.h1.2 cc.h1.2).1
  have eb : B a b c = 0 := by simpa [ca.h3] using (ho _ _ _ ca.h1.2 cb.h1.2 cc.h1.2).2
  have fa : A a' b' c' = 0 := by simpa [ca.h3.symm] using (ho _ _ _ ca.h2.2 cb.h2.2 cc.h2.2).1
  have fb : B a' b' c' = -1 := by simpa using (ho _ _ _ ca.h2.2 cb.h2.2 cc.h2.2).2
  have da := G.dj a b c
  have db := G.dj a' b' c'
  have hu : U a b c = 0 := by omega
  have hu' : U a' b' c' = 0 := by have := G.t2; omega
  have wa : W a b c = 0 := by unfold W; rw [ea,eb,ht]; decide
  have wb : W a' b' c' = 0 := by unfold W; rw [fa,fb,G.t2]; decide
  have hd : ∀ x y z, W x y z ≠ 0 → x < n+2 ∧ y < n+2 ∧ z < n+2 := by
    intro x y z hw
    by_cases hh : V x y z ≠ 0
    · have := G.bd2 _ _ _ hh; omega
    have h' : A x y z ≠ 0 ∨ B x y z ≠ 0 := by unfold W at hw; omega
    have hh' : code a a' n x < 6 ∧ code b b' n y < 6 ∧ code c c' n z < 6 := by
      rcases h' with he|he
      · exact bdT T1 T_bd.1 x y z he
      · exact bdT T2 T_bd.2 x y z he
    exact ⟨code_lt ca (by omega),code_lt cb (by omega),code_lt cc (by omega)⟩
  have hav : ∀ x y z, A x y z = 0 ∨ A x y z = 1 ∨ A x y z = -1 :=
    fun _ _ _ => bdOk_val T_bd.1 _
  have hbv : ∀ x y z, B x y z = 0 ∨ B x y z = 1 ∨ B x y z = -1 :=
    fun _ _ _ => bdOk_val T_bd.2 _
  have same : ∀ x y z, x < n → y < n → z < n → W x y z = 0 ∨ W x y z = V x y z := by
    intro x y z hx hy hz
    by_cases h1 : x = a ∧ y = b ∧ z = c
    · obtain ⟨rfl,rfl,rfl⟩ := h1; exact Or.inl wa
    by_cases h2 : x = a' ∧ y = b' ∧ z = c'
    · obtain ⟨rfl,rfl,rfl⟩ := h2; exact Or.inl wb
    right; unfold W
    rw [(ho x y z hx hy hz).1,(ho x y z hx hy hz).2,ite_eq_right h1,ite_eq_right h2]; omega
  have nilL : LineSums n 0 (fun _ _ _ => 0) := by
    constructor <;> intros <;> rw [ite_self] <;> exact sumN_zero (fun _ _ => rfl)
  have LA : LineSums (n+2) 1 A := by
    have e := ls_step ca cb cc (e:=1) (fun _ _ _ h => absurd rfl h) nilL T_bd.1
      (fun p r hp hr => ⟨(hls p r hp hr).1.1.1.1.1, (hls p r hp hr).1.1.1.1.2, (hls p r hp hr).1.1.1.2⟩)
    unfold ext at e; simp only [Int.zero_add] at e; exact e
  have LB : LineSums (n+2) (-1) B := by
    have e := ls_step ca cb cc (e:=-1) (fun _ _ _ h => absurd rfl h) nilL T_bd.2
      (fun p r hp hr => ⟨(hls p r hp hr).1.1.2,(hls p r hp hr).1.2,(hls p r hp hr).2⟩)
    unfold ext at e; simp only [Int.zero_add] at e; exact e
  refine ⟨W,⟨?_,hd,G.v1,?_,?_,G.s1.pad G.bd1,?_,G.t1,vb,?_⟩,
    ⟨⟨ca.h1.1,by have := ca.h1; omega⟩,⟨ca.h2.1,by have := ca.h2; omega⟩,ca.h3⟩,
    ⟨⟨cb.h1.1,by have := cb.h1; omega⟩,⟨cb.h2.1,by have := cb.h2; omega⟩,cb.h3⟩,
    ⟨by have := cc.h1; omega,by have := cc.h1; omega,by omega⟩,va⟩
  · intro x y z h; have := G.bd1 _ _ _ h; omega
  · intro x y z
    by_cases h : x < n ∧ y < n ∧ z < n
    · have := same _ _ _ h.1 h.2.1 h.2.2; have := G.v2 x y z; omega
    have dz : A x y z = 0 ∨ B x y z = 0 := (told x y z).2
    unfold W; rw [new2 _ _ _ h]; have := hav x y z; have := hbv x y z; omega
  · intro x y z
    by_cases h : x < n ∧ y < n ∧ z < n
    · have := same _ _ _ h.1 h.2.1 h.2.2; have := G.dj x y z; omega
    exact Or.inl (new1 _ _ _ h)
  · have e := ((G.s2.pad G.bd2).comb LA 1 (-1)).comb LB 1 1
    simp only [Int.one_mul,Int.neg_mul] at e
    rw [show -(s:Int) + -1 + -1 = -((s+2:Nat):Int) by omega] at e
    simpa only [W,Int.sub_eq_add_neg] using e
  · intro h hs hX hY hZ h1 h2
    let L := h a b n
    let K : Fn := fun x y z => h x y z + L * A x y z
    have hx : ∀ y z, ¬ spX y z → sumN (n+2) (fun x => K x y z) = 0 := by
      intro y z he; unfold K; rw [sumN_add,sumN_mul,LA.X,ite_eq_right he,hX _ _ he]; simp
    have hy : ∀ x z, ¬ spY x z → sumN (n+2) (fun y => K x y z) = 0 := by
      intro x z he; unfold K; rw [sumN_add,sumN_mul,LA.Y,ite_eq_right he,hY _ _ he]; simp
    have hz : ∀ x y, ¬ spZ x y → sumN (n+2) (fun z => K x y z) = 0 := by
      intro x y he; unfold K; rw [sumN_add,sumN_mul,LA.Z,ite_eq_right he,hZ _ _ he]; simp
    have hnz := clearNew ca cb cc K (fun x y z hn he => by
      change A x y z ≠ 0 ∨ B x y z ≠ 0
      apply Classical.byContradiction; intro h0
      have hA : A x y z = 0 := by omega
      unfold K at he; rw [hA,Int.mul_zero,Int.add_zero] at he
      rcases hs _ _ _ he with e|e
      · exact e (new1 _ _ _ hn)
      · unfold W at e; rw [new2 _ _ _ hn] at e; omega) hx hy hz
      (by unfold K; rw [za.1]; simp [L]; omega) (by unfold K; rw [h2,zb.1]; simp)
    have hzero : ∀ x y z, U x y z = 0 → W x y z = 0 → h x y z = 0 := by
      intro x y z hU hW; apply Classical.byContradiction; intro he; have := hs _ _ _ he; omega
    have h0 : ∀ x y z, K x y z = 0 := by
      apply G.rigid K
      · intro x y z he
        have hn : x < n ∧ y < n ∧ z < n := Classical.byContradiction fun h0 => he (hnz _ _ _ h0)
        by_cases hp : x = a ∧ y = b ∧ z = c
        · obtain ⟨rfl,rfl,rfl⟩ := hp; exact Or.inr (by omega)
        unfold K at he; rw [(ho _ _ _ hn.1 hn.2.1 hn.2.2).1,ite_eq_right hp,Int.mul_zero,Int.add_zero] at he
        have := same _ _ _ hn.1 hn.2.1 hn.2.2; have := hs _ _ _ he; omega
      · intro y z hsp; rw [← hx y z hsp]; exact (sumN_ext (by omega) (fun x hx => hnz x y z (by omega))).symm
      · intro x z hsp; rw [← hy x z hsp]; exact (sumN_ext (by omega) (fun y hy => hnz x y z (by omega))).symm
      · intro x y hsp; rw [← hz x y hsp]; exact (sumN_ext (by omega) (fun z hz => hnz x y z (by omega))).symm
      · have he : U i j k ≠ 0 := by have := G.t1; omega
        obtain ⟨hi,hj,hk⟩ := G.bd1 _ _ _ he
        have hp : ¬ (i = a ∧ j = b ∧ k = c) := by
          rintro ⟨rfl,rfl,rfl⟩; exact he hu
        unfold K; rw [h1,(ho i j k hi hj hk).1,ite_eq_right hp]; simp
      · unfold K; rw [hzero _ _ _ hu' wb,fa]; simp
    have hL := h0 a b c
    unfold K at hL; rw [hzero _ _ _ hu wa,ea,Int.mul_one,Int.zero_add] at hL
    intro x y z
    simpa only [K,hL,Int.zero_mul,Int.add_zero] using h0 x y z

theorem Start.step {r s} (H : Start r s) : Start r (s+2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,G,E⟩ := H
  unfold Start; rw [← Nat.add_assoc]
  obtain ⟨_,G',E'⟩ := raiseSecond G E
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,G',E'⟩

end HexMin
#print axioms HexMin.Start.step

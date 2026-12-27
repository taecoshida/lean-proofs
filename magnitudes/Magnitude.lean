import Duo

/-! Rigidity forces every nonzero kernel array on the support to
use both classes. The primitive magnitudes may be any coprime pair. -/
namespace HexMin
set_option maxRecDepth 40000
set_option maxHeartbeats 2200000

def ExactPair {q : Nat} (g : Arr 3 q) (r s : Nat) :=
  IsCircuit g ∧ Primitive g ∧ HasMax g s ∧ HasMin g r ∧
  ∀ x, g x ≠ 0 → (g x).natAbs = r ∨ (g x).natAbs = s

theorem Duo.result {n r s g1 g2 a b c a' b' c'}
    (G : Duo n r s g1 g2 a b c a' b' c') (hr : 0 < r) (hrs : r ≤ s)
    (hc : Nat.Coprime r s) {q} (hn : n ≤ q) :
    ∃ g : Arr 3 q, ExactPair g r s ∧
    ∀ x, g x ≠ 0 → g1 (x 0) (x 1) (x 2) ≠ 0 ∨ g2 (x 0) (x 1) (x 2) ≠ 0 := by
  let F : Fn := fun x y z => (s : Int) * g1 x y z + (r : Int) * g2 x y z
  have hF : ∀ x y z, F x y z = (s : Int) * g1 x y z + (r : Int) * g2 x y z := fun _ _ _ => rfl
  -- values
  have val : ∀ x y z, (F x y z = 0 ∧ g1 x y z = 0 ∧ g2 x y z = 0) ∨
      ((F x y z).natAbs = s ∧ g1 x y z ≠ 0 ∧ g2 x y z = 0) ∨ ((F x y z).natAbs = r ∧ g2 x y z ≠ 0 ∧ g1 x y z = 0) := by
    intro x y z; rw [hF]
    rcases G.v1 x y z with h1 | h1 | h1 <;> rcases G.v2 x y z with h2 | h2 | h2 <;> have h3 := G.dj x y z <;>
      rw [h1, h2] at h3 ⊢ <;> simp at h3 ⊢ <;> omega
  have sup : ∀ x y z, F x y z ≠ 0 → g1 x y z ≠ 0 ∨ g2 x y z ≠ 0 := by
    intro x y z h; rcases val x y z with h1 | h1 | h1
    · exact absurd h1.1 h
    · exact .inl h1.2.1
    · exact .inr h1.2.1
  have bd : ∀ x y z, F x y z ≠ 0 → x < n ∧ y < n ∧ z < n := by
    intro x y z h; rcases sup x y z h with h | h
    · exact G.bd1 _ _ _ h
    · exact G.bd2 _ _ _ h
  have ls : LineSums n 0 F := by
    have := G.s1.comb G.s2 s r
    rwa [show (s:Int)*r + (r:Int)* -(s:Int) = 0 by rw [Int.mul_neg,Int.mul_comm]; omega] at this
  have hsg := G.t1
  have ma := G.bd1 a b c (by omega)
  have ma' := G.bd2 a' b' c' (by rw [G.t2]; decide)
  let P : Pt 3 q := mk3 a b c (by omega) (by omega) (by omega)
  let P' : Pt 3 q := mk3 a' b' c' (by omega) (by omega) (by omega)
  have cP : (cut q F P).natAbs = s := by
    show (F a b c).natAbs = _
    have := G.dj a b c
    rw [hF,show g2 a b c = 0 by omega]
    rcases hsg with h|h <;> rw [h] <;> simp
  have cp0 : cut q F P ≠ 0 := by omega
  have cP' : cut q F P' = r := by
    show F a' b' c' = _; have := G.dj a' b' c'; rw [hF, G.t2]; rw [G.t2] at this
    rw [show g1 a' b' c' = 0 by omega]; omega
  refine ⟨cut q F, ⟨⟨cut_ker hn bd ls, ⟨P,cp0⟩,?_⟩,?_,⟨⟨P,cp0,cP⟩,?_⟩,
    ⟨⟨P',by rw [cP']; omega, by rw [cP']; omega⟩,?_⟩,?_⟩,fun _ he => sup _ _ _ he⟩
  · -- minimality
    intro h hh hne hs x hx
    let E := extend h
    have Esup : ∀ x y z, E x y z ≠ 0 → g1 x y z ≠ 0 ∨ g2 x y z ≠ 0 := by
      intro x y z hE
      have hb : x < q ∧ y < q ∧ z < q := Classical.byContradiction fun hc => hE (by simp only [E, extend]; rw [dite_eq_right hc])
      simp only [E, extend] at hE; rw [dite_eq_left hb] at hE
      exact sup x y z (hs _ hE)
    have El : LineSums n 0 E := by
      have hq := extend_ker hh (by omega : 0 < q)
      have z0 : ∀ x y z, ¬ (x < n ∧ y < n ∧ z < n) → E x y z = 0 := fun x y z hc => Classical.byContradiction fun h1 => by
        rcases Esup x y z h1 with h2 | h2
        · exact hc (G.bd1 _ _ _ h2)
        · exact hc (G.bd2 _ _ _ h2)
      constructor
      · intro y z; rw [← hq.X y z]; exact (sumN_ext hn fun x hx => z0 _ _ _ (by omega)).symm
      · intro y z; rw [← hq.Y y z]; exact (sumN_ext hn fun x hx => z0 _ _ _ (by omega)).symm
      · intro y z; rw [← hq.Z y z]; exact (sumN_ext hn fun x hx => z0 _ _ _ (by omega)).symm
    -- subtract the right combination of the two classes
    let L := E a b c * (-g1 a b c)
    let K : Fn := fun x y z => 1 * E x y z + 1 * (L * g1 x y z + (-(E a' b' c')) * g2 x y z)
    have hK : ∀ x y z, K x y z = 1 * E x y z + 1 * (L * g1 x y z + (-(E a' b' c')) * g2 x y z) := fun _ _ _ => rfl
    have Kl := El.comb (G.s1.comb G.s2 L (-(E a' b' c'))) 1 1
    have d1 := G.dj a b c; have d2 := G.dj a' b' c'; rw [G.t2] at d2
    have K0 := G.rigid K
      (by intro x y z hk; apply Classical.byContradiction; intro hc
          have h1 : g1 x y z = 0 := by omega
          have h2 : g2 x y z = 0 := by omega
          have h3 : E x y z = 0 := Classical.byContradiction fun h3 => hc (Esup x y z h3)
          apply hk; rw [hK, h1, h2, h3]; simp)
      (by intro y z hsp; have := Kl.X y z; rwa [ite_eq_right hsp] at this)
      (by intro y z hsp; have := Kl.Y y z; rwa [ite_eq_right hsp] at this)
      (by intro y z hsp; have := Kl.Z y z; rwa [ite_eq_right hsp] at this)
      (by rw [hK,show g2 a b c = 0 by omega]; unfold L
          rcases hsg with h|h <;> rw [h] <;> simp <;> omega)
      (by rw [hK, G.t2, show g1 a' b' c' = 0 by omega]; omega)
    have Eval : ∀ x y z, E x y z = -(L * g1 x y z) + E a' b' c' * g2 x y z := by
      intro x y z; have := K0 x y z; rw [hK, Int.neg_mul] at this; omega
    -- the balance on a special line links the two coefficients
    have link : L * r + E a' b' c' * (s:Int) = 0 := by
      have h1 := El.X 0 0; rw [ite_self] at h1
      have h2 := (G.s1.comb G.s2 (-(L)) (E a' b' c')).X 0 0
      rw [ite_eq_left (by decide)] at h2
      rw [sumN_congr (g := fun x => -(L) * g1 x 0 0 + E a' b' c' * g2 x 0 0)
        (fun x _ => by rw [Eval, Int.neg_mul]), h2, Int.neg_mul, Int.mul_neg] at h1
      omega
    have nzz : L ≠ 0 ∧ E a' b' c' ≠ 0 := by
      have e1 : L = 0 → E a' b' c' = 0 := by
        intro h0; rw [h0, Int.zero_mul, Int.zero_add] at link
        rcases Int.mul_eq_zero.1 link with h | h
        · exact h
        · omega
      have e2 : E a' b' c' = 0 → L = 0 := by
        intro h0; rw [h0, Int.zero_mul, Int.add_zero] at link
        rcases Int.mul_eq_zero.1 link with h | h
        · exact h
        · omega
      have e3 : ¬ (L = 0 ∧ E a' b' c' = 0) := by
        rintro ⟨h1, h2⟩; obtain ⟨y, hy⟩ := hne; apply hy
        rw [← extend_eq h y]; show E _ _ _ = 0; rw [Eval, h1, h2]; simp
      exact ⟨fun h => e3 ⟨h, e1 h⟩, fun h => e3 ⟨e2 h, h⟩⟩
    rw [← extend_eq h x]; show E _ _ _ ≠ 0; rw [Eval]
    rcases val (x 0) (x 1) (x 2) with h1 | h1 | h1
    · exact absurd h1.1 hx
    · rw [h1.2.2, Int.mul_zero, Int.add_zero]; intro h0
      exact Int.mul_ne_zero nzz.1 h1.2.1 (by omega)
    · rw [h1.2.2, Int.mul_zero, Int.neg_zero, Int.zero_add]; exact Int.mul_ne_zero nzz.2 h1.2.1
  · intro d hd
    have h1 := hd P; have h2 := hd P'
    have hs : d ∣ s := by rw [← cP]; exact Int.natAbs_dvd_natAbs.mpr h1
    have hr' : d ∣ r := by rw [cP'] at h2; exact Int.natCast_dvd_natCast.mp h2
    exact Nat.dvd_one.mp ((by have hh := Nat.dvd_gcd hr' hs; rwa [hc.gcd_eq_one] at hh))
  · intro x; rcases val (x 0) (x 1) (x 2) with h | h | h
    · show (F _ _ _).natAbs ≤ _; rw [h.1]; simp
    · show (F _ _ _).natAbs ≤ _; omega
    · show (F _ _ _).natAbs ≤ _; omega
  · intro x hx; rcases val (x 0) (x 1) (x 2) with h | h | h
    · exact absurd h.1 hx
    · show _ ≤ (F _ _ _).natAbs; omega
    · show _ ≤ (F _ _ _).natAbs; omega
  · intro x hx; change F _ _ _ ≠ 0 at hx
    rcases val (x 0) (x 1) (x 2) with h | h | h
    · exact absurd h.1 hx
    · exact Or.inr h.1
    · exact Or.inl h.1

end HexMin
#print axioms HexMin.Duo.result

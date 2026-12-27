import HexMin.Certs
import HexMin.LowDim
import HexMin.Q3D3
import HexMin.Family
/-! Main theorems. -/
namespace HexMin

/-- a table/function on ℕ³ read as an array on [q]^3 -/
def cut (q : Nat) (G : Fn) : Arr 3 q := fun x => G (x 0) (x 1) (x 2)

def mk3 {q} (i j k : Nat) (hi : i < q) (hj : j < q) (hk : k < q) : Pt 3 q :=
  fun t => if t = 0 then ⟨i, hi⟩ else if t = 1 then ⟨j, hj⟩ else ⟨k, hk⟩

theorem mk3_eta {q} (x : Pt 3 q) : mk3 (x 0) (x 1) (x 2) (x 0).isLt (x 1).isLt (x 2).isLt = x := by
  funext t
  match t with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

theorem upd_mk3_0 {q i j k v} (hi : i < q) (hj : j < q) (hk : k < q) (hv : v < q) :
    upd (mk3 i j k hi hj hk) 0 ⟨v, hv⟩ = mk3 v j k hv hj hk := by
  funext t; match t with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
theorem upd_mk3_1 {q i j k v} (hi : i < q) (hj : j < q) (hk : k < q) (hv : v < q) :
    upd (mk3 i j k hi hj hk) 1 ⟨v, hv⟩ = mk3 i v k hi hv hk := by
  funext t; match t with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
theorem upd_mk3_2 {q i j k v} (hi : i < q) (hj : j < q) (hk : k < q) (hv : v < q) :
    upd (mk3 i j k hi hj hk) 2 ⟨v, hv⟩ = mk3 i j v hi hj hv := by
  funext t; match t with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

def extend {q} (h : Arr 3 q) : Fn := fun i j k =>
  if hh : i < q ∧ j < q ∧ k < q then h (mk3 i j k hh.1 hh.2.1 hh.2.2) else 0

theorem extend_eq {q} (h : Arr 3 q) (x : Pt 3 q) : extend h (x 0) (x 1) (x 2) = h x := by
  unfold extend; rw [dite_eq_left ⟨(x 0).isLt, (x 1).isLt, (x 2).isLt⟩, mk3_eta]

theorem extend_ker {q} {h : Arr 3 q} (hh : InKer h) (hq : 0 < q) : LineSums q 0 (extend h) := by
  constructor
  · intro y z; rw [ite_self]
    by_cases hb : y < q ∧ z < q
    · have := hh 0 (mk3 0 y z hq hb.1 hb.2); rw [lineSum_eq] at this; rw [← this]
      apply sumN_congr; intro v hv; simp only [hv, dite_eq_left, upd_mk3_0, extend, hb, and_self]
    · exact sumN_zero fun x _ => by unfold extend; rw [dite_eq_right (by omega)]
  · intro x z; rw [ite_self]
    by_cases hb : x < q ∧ z < q
    · have := hh 1 (mk3 x 0 z hb.1 hq hb.2); rw [lineSum_eq] at this; rw [← this]
      apply sumN_congr; intro v hv; simp only [hv, dite_eq_left, upd_mk3_1, extend, hb, and_self]
    · exact sumN_zero fun y _ => by unfold extend; rw [dite_eq_right (by omega)]
  · intro x y; rw [ite_self]
    by_cases hb : x < q ∧ y < q
    · have := hh 2 (mk3 x y 0 hb.1 hb.2 hq); rw [lineSum_eq] at this; rw [← this]
      apply sumN_congr; intro v hv; simp only [hv, dite_eq_left, upd_mk3_2, extend, hb, and_self]
    · exact sumN_zero fun z _ => by unfold extend; rw [dite_eq_right (by omega)]

theorem cut_ker {q n} {G : Fn} (hn : n ≤ q) (hb : ∀ x y z, G x y z ≠ 0 → x < n ∧ y < n ∧ z < n) (h : LineSums n 0 G) :
    InKer (cut q G) := by
  have z0 : ∀ x y z, ¬ (x < n ∧ y < n ∧ z < n) → G x y z = 0 := fun x y z hh => Classical.byContradiction fun h1 => hh (hb x y z h1)
  intro i x; rw [lineSum_eq]
  match i with
  | 0 =>
    have e := h.X (x 1) (x 2); rw [ite_self] at e
    rw [← e, ← sumN_ext (N := q) hn (fun v hv => z0 _ _ _ (by omega))]
    apply sumN_congr; intro v hv; rw [dite_eq_left hv]; rfl
  | 1 =>
    have e := h.Y (x 0) (x 2); rw [ite_self] at e
    rw [← e, ← sumN_ext (N := q) hn (fun v hv => z0 _ _ _ (by omega))]
    apply sumN_congr; intro v hv; rw [dite_eq_left hv]; rfl
  | 2 =>
    have e := h.Z (x 0) (x 1); rw [ite_self] at e
    rw [← e, ← sumN_ext (N := q) hn (fun v hv => z0 _ _ _ (by omega))]
    apply sumN_congr; intro v hv; rw [dite_eq_left hv]; rfl

theorem LineSums.comb {n u v} {g h : Fn} (hg : LineSums n u g) (hh : LineSums n v h) (s t : Int) :
    LineSums n (s * u + t * v) (fun x y z => s * g x y z + t * h x y z) := by
  constructor
  · intro y z; rw [sumN_add, sumN_mul, sumN_mul, hg.X, hh.X]; split <;> simp
  · intro y z; rw [sumN_add, sumN_mul, sumN_mul, hg.Y, hh.Y]; split <;> simp
  · intro y z; rw [sumN_add, sumN_mul, sumN_mul, hg.Z, hh.Z]; split <;> simp

/-- a Good state gives a primitive circuit with entries exactly ±r, ±(r+1) in [q]^3 for every q ≥ n -/
theorem Good.circuit {n r g1 g2 a b c a' b' c'} (G : Good n r g1 g2 a b c a' b' c') (hr : 0 < r) {q} (hn : n ≤ q) :
    ∃ g : Arr 3 q, IsCircuit g ∧ Primitive g ∧ HasMax g (r+1) ∧ HasMin g r := by
  let F : Fn := fun x y z => (r+1 : Int) * g1 x y z + (r : Int) * g2 x y z
  have hF : ∀ x y z, F x y z = (r+1 : Int) * g1 x y z + (r : Int) * g2 x y z := fun _ _ _ => rfl
  -- values
  have val : ∀ x y z, (F x y z = 0 ∧ g1 x y z = 0 ∧ g2 x y z = 0) ∨
      ((F x y z).natAbs = r+1 ∧ g1 x y z ≠ 0 ∧ g2 x y z = 0) ∨ ((F x y z).natAbs = r ∧ g2 x y z ≠ 0 ∧ g1 x y z = 0) := by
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
    have := G.s1.comb G.s2 (r+1) r
    rwa [show ((r:Int)+1) * (r:Int) + (r:Int) * -((r:Int)+1) = 0 by rw [Int.mul_neg, Int.mul_comm]; omega] at this
  have ma := G.ma; have ma' := G.ma'
  let P : Pt 3 q := mk3 a b c (by omega) (by omega) (by omega)
  let P' : Pt 3 q := mk3 a' b' c' (by omega) (by omega) (by omega)
  have cP : cut q F P = -(r+1 : Int) := by
    show F a b c = _; have := G.dj a b c; rw [hF, G.t1]; rw [G.t1] at this
    rw [show g2 a b c = 0 by omega]; omega
  have cP' : cut q F P' = r := by
    show F a' b' c' = _; have := G.dj a' b' c'; rw [hF, G.t2]; rw [G.t2] at this
    rw [show g1 a' b' c' = 0 by omega]; omega
  refine ⟨cut q F, ⟨cut_ker hn bd ls, ⟨P, by rw [cP]; omega⟩, ?_⟩, ?_, ⟨⟨P, by rw [cP]; omega, by rw [cP]; omega⟩, ?_⟩, ⟨⟨P', by rw [cP']; omega, by rw [cP']; omega⟩, ?_⟩⟩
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
    let K : Fn := fun x y z => 1 * E x y z + 1 * (E a b c * g1 x y z + (-(E a' b' c')) * g2 x y z)
    have hK : ∀ x y z, K x y z = 1 * E x y z + 1 * (E a b c * g1 x y z + (-(E a' b' c')) * g2 x y z) := fun _ _ _ => rfl
    have Kl := El.comb (G.s1.comb G.s2 (E a b c) (-(E a' b' c'))) 1 1
    have d1 := G.dj a b c; have d2 := G.dj a' b' c'; rw [G.t1] at d1; rw [G.t2] at d2
    have K0 := G.rigid K
      (by intro x y z hk; apply Classical.byContradiction; intro hc
          have h1 : g1 x y z = 0 := by omega
          have h2 : g2 x y z = 0 := by omega
          have h3 : E x y z = 0 := Classical.byContradiction fun h3 => hc (Esup x y z h3)
          apply hk; rw [hK, h1, h2, h3]; simp)
      (by intro y z hsp; have := Kl.X y z; rwa [ite_eq_right hsp] at this)
      (by intro y z hsp; have := Kl.Y y z; rwa [ite_eq_right hsp] at this)
      (by intro y z hsp; have := Kl.Z y z; rwa [ite_eq_right hsp] at this)
      (by rw [hK, G.t1, show g2 a b c = 0 by omega]; omega)
      (by rw [hK, G.t2, show g1 a' b' c' = 0 by omega]; omega)
    have Eval : ∀ x y z, E x y z = -(E a b c * g1 x y z) + E a' b' c' * g2 x y z := by
      intro x y z; have := K0 x y z; rw [hK, Int.neg_mul] at this; omega
    -- the balance on a special line links the two coefficients
    have link : E a b c * r + E a' b' c' * (r+1) = 0 := by
      have h1 := El.X 0 0; rw [ite_self] at h1
      have h2 := (G.s1.comb G.s2 (-(E a b c)) (E a' b' c')).X 0 0
      rw [ite_eq_left (by decide)] at h2
      rw [sumN_congr (g := fun x => -(E a b c) * g1 x 0 0 + E a' b' c' * g2 x 0 0)
        (fun x _ => by rw [Eval, Int.neg_mul]), h2, Int.neg_mul, Int.mul_neg] at h1
      omega
    have nzz : E a b c ≠ 0 ∧ E a' b' c' ≠ 0 := by
      have e1 : E a b c = 0 → E a' b' c' = 0 := by
        intro h0; rw [h0, Int.zero_mul, Int.zero_add] at link
        rcases Int.mul_eq_zero.1 link with h | h
        · exact h
        · omega
      have e2 : E a' b' c' = 0 → E a b c = 0 := by
        intro h0; rw [h0, Int.zero_mul, Int.add_zero] at link
        rcases Int.mul_eq_zero.1 link with h | h
        · exact h
        · omega
      have e3 : ¬ (E a b c = 0 ∧ E a' b' c' = 0) := by
        rintro ⟨h1, h2⟩; obtain ⟨y, hy⟩ := hne; apply hy
        rw [← extend_eq h y]; show E _ _ _ = 0; rw [Eval, h1, h2]; simp
      exact ⟨fun h => e3 ⟨h, e1 h⟩, fun h => e3 ⟨e2 h, h⟩⟩
    rw [← extend_eq h x]; show E _ _ _ ≠ 0; rw [Eval]
    rcases val (x 0) (x 1) (x 2) with h1 | h1 | h1
    · exact absurd h1.1 hx
    · rw [h1.2.2, Int.mul_zero, Int.add_zero]; intro h0
      exact Int.mul_ne_zero nzz.1 h1.2.1 (by omega)
    · rw [h1.2.2, Int.mul_zero, Int.neg_zero, Int.zero_add]; exact Int.mul_ne_zero nzz.2 h1.2.1
  · -- primitive
    intro d hd
    have h1 := hd P; have h2 := hd P'
    rw [cP] at h1; rw [cP'] at h2
    have h3 := Int.dvd_add h1 h2
    rw [show -((r:Int)+1) + (r:Int) = -1 by omega] at h3
    have h4 : (d:Int) ∣ 1 := by have := (Int.dvd_neg (a := (d:Int)) (b := (1:Int))).1 h3; exact this
    have h5 : d ∣ 1 := by exact_mod_cast h4
    exact Nat.dvd_one.1 h5
  · intro x; rcases val (x 0) (x 1) (x 2) with h | h | h
    · show (F _ _ _).natAbs ≤ _; rw [h.1]; simp
    · show (F _ _ _).natAbs ≤ _; omega
    · show (F _ _ _).natAbs ≤ _; omega
  · intro x hx; rcases val (x 0) (x 1) (x 2) with h | h | h
    · exact absurd h.1 hx
    · show _ ≤ (F _ _ _).natAbs; omega
    · show _ ≤ (F _ _ _).natAbs; omega

theorem primitive_of_min_one {D q} {g : Arr D q} (h : HasMin g 1) : Primitive g := by
  intro d hd; obtain ⟨⟨x, _, hx⟩, _⟩ := h
  have := Int.natAbs_dvd_natAbs.2 (hd x); rw [hx] at this
  exact Nat.dvd_one.1 (by simpa using this)

/-! ## The theorems -/

/-- Theorem A (existence): q = 3, dimension 4 -/
theorem thmA_exists : ∃ g : Arr 4 3, Critical g ∧ Primitive g :=
  ⟨_, ⟨T34_circuit, 3, 1, T34_vals.1, T34_vals.2, by decide⟩, primitive_of_min_one T34_vals.2⟩

/-- Theorem A (non-existence): q = 3, dimension ≤ 3 -/
theorem thmA_not_exists : ∀ D, D ≤ 3 → ¬ ∃ g : Arr D 3, Critical g := by
  intro D hD
  by_cases h : D ≤ 2
  · exact no_critical_le_two h
  · have : D = 3 := by omega
    subst this; exact no_critical_q3d3

/-- Theorem B (existence), for every q ≥ 4 : dimension 3 -/
theorem thmB_exists {q : Nat} (hq : 4 ≤ q) : ∃ g : Arr 3 q, Critical g ∧ Primitive g := by
  by_cases h4 : q = 4
  · subst h4
    exact ⟨_, ⟨T43_circuit, 2, 1, T43_vals.1, T43_vals.2, by decide⟩, primitive_of_min_one T43_vals.2⟩
  · obtain ⟨g1, g2, a, b, c, a', b', c', G⟩ := family ((q-1)/2 - 2)
    have e : (q-1)/2 - 2 + 2 = (q-1)/2 := by omega
    rw [e] at G
    obtain ⟨g, h1, h2, h3, h4'⟩ := G.circuit (q := q) (by omega) (by omega)
    refine ⟨g, ⟨h1, _, _, h3, h4', ?_⟩, h2⟩
    unfold rhoNum rhoDen; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Main theorem**: for every q ≥ 3 the least dimension carrying a critical circuit is dmin q = 4 (q = 3), 3 (q ≥ 4). -/
theorem dmin_spec (q : Nat) (hq : 3 ≤ q) :
    (∃ g : Arr (dmin q) q, Critical g ∧ Primitive g) ∧ ∀ D, D < dmin q → ¬ ∃ g : Arr D q, Critical g := by
  by_cases h3 : q = 3
  · subst h3; exact ⟨thmA_exists, fun D hD => thmA_not_exists D (by have : dmin 3 = 4 := rfl
                                                                    omega)⟩
  · have e : dmin q = 3 := by unfold dmin; rw [ite_eq_right h3]
    rw [e]; exact ⟨thmB_exists (by omega), fun D hD => no_critical_le_two (by omega)⟩

end HexMin

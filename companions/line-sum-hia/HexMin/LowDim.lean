import HexMin.Sums
/-! Dimension ≤ 2: every nonzero kernel array contains a nonzero {-1,0,1}-valued kernel array in its support,
    hence every circuit has H = m. -/
namespace HexMin

theorem sumN_exists_ne {n f} (h : sumN n f ≠ 0) : ∃ x, x < n ∧ f x ≠ 0 :=
  Classical.byContradiction fun hh => h (sumN_zero fun x hx => Classical.byContradiction fun hne => hh ⟨x, hx, hne⟩)

theorem sumN_nonneg {n f} (h : ∀ x, x < n → 0 ≤ f x) : 0 ≤ sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN]; have := ih (fun x hx => h x (by omega)); have := h n (by omega); omega

theorem sumN_pos {n f} (h : ∀ x, x < n → 0 ≤ f x) {p} (hp : p < n) (hp2 : 0 < f p) : 0 < sumN n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumN]
    have h1 := sumN_nonneg (fun x hx => h x (Nat.lt_succ_of_lt hx) : ∀ x, x < n → 0 ≤ f x)
    have h2 := h n (by omega)
    by_cases hpn : p = n
    · subst hpn; omega
    · have := ih (fun x hx => h x (by omega)) (by omega); omega

theorem sumN_neg (n f) : sumN n (fun x => - f x) = - sumN n f := by
  have := sumN_mul n (-1) f; simp only [Int.neg_mul, Int.one_mul] at this; exact this

/-- a vanishing sum with a positive term has a negative term -/
theorem exists_neg {n f} (h : sumN n f = 0) {p} (hp : p < n) (hp2 : 0 < f p) : ∃ x, x < n ∧ f x < 0 := by
  apply Classical.byContradiction; intro hh
  have := sumN_pos (fun x hx => by
    apply Classical.byContradiction; intro h0; exact hh ⟨x, hx, by omega⟩) hp hp2
  omega

theorem exists_pos {n f} (h : sumN n f = 0) {p} (hp : p < n) (hp2 : f p < 0) : ∃ x, x < n ∧ 0 < f x := by
  have := exists_neg (f := fun x => - f x) (by rw [sumN_neg, h]; rfl) hp (by omega)
  obtain ⟨x, hx, h2⟩ := this; exact ⟨x, hx, by omega⟩

theorem sumN_ind {n p} (hp : p < n) (P : Nat → Prop) [DecidablePred P] (h : ∀ x, P x ↔ x = p) :
    sumN n (fun x => if P x then (1:Int) else 0) = 1 := by
  have e : sumN n (fun x => if P x then (1:Int) else 0) = sumN n (fun x => if x = p then 1 else 0) :=
    sumN_congr fun x _ => by simp only [h x]
  rw [e, sumN_single n p 1 hp]

/-- pigeonhole: a map from {0..n} into {0..n-1} is not injective -/
theorem pigeon : ∀ (n : Nat) (f : Nat → Nat), (∀ k, k ≤ n → f k < n) → ∃ a b, a < b ∧ b ≤ n ∧ f a = f b := by
  intro n
  induction n with
  | zero => intro f h; exact absurd (h 0 (by omega)) (by omega)
  | succ n ih =>
    intro f h
    by_cases hx : ∃ a, a < n + 1 ∧ f a = f (n+1)
    · obtain ⟨a, ha, he⟩ := hx; exact ⟨a, n+1, ha, by omega, he⟩
    · -- swap the value n with f (n+1)
      let g : Nat → Nat := fun k => if f k = n then f (n+1) else f k
      have hlast := h (n+1) (by omega)
      have hne : ∀ a, a ≤ n → f a ≠ f (n+1) := fun a ha he => hx ⟨a, by omega, he⟩
      obtain ⟨a, b, hab, hb, he⟩ := ih g (by
        intro k hk; simp only [g]; have := h k (by omega); have := hne k hk; split <;> omega)
      refine ⟨a, b, hab, by omega, ?_⟩
      have h1 := hne a (by omega); have h2 := hne b (by omega)
      simp only [g] at he; split at he <;> split at he <;> omega

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => f (iter f k x)

theorem iter_add (f a b x) : iter f (a + b) x = iter f a (iter f b x) := by
  induction a with
  | zero => simp [iter]
  | succ a ih => rw [Nat.succ_add]; simp only [iter, ih]

theorem iter_lt {f : Nat → Nat} {q} (hf : ∀ i, i < q → f i < q) {x} (hx : x < q) (k) : iter f k x < q := by
  induction k with
  | zero => exact hx
  | succ k ih => exact hf _ ih

/-- a self-map of {0..q-1} has a nonempty set C on which it is bijective -/
theorem exists_cycle {q} {f : Nat → Nat} (hf : ∀ i, i < q → f i < q) {x} (hx : x < q)  :
    ∃ (C : Nat → Prop) (y : Nat), C y ∧ (∀ i, C i → ∃ k, i = iter f k x) ∧ (∀ i, C i → C (f i)) ∧
      (∀ i, C i → ∃ j, C j ∧ f j = i) ∧ (∀ i j, C i → C j → f i = f j → i = j) := by
  obtain ⟨a, b, hab, _, he⟩ := pigeon q (fun k => iter f k x) (fun k _ => iter_lt hf hx k)
  have he' : iter f a x = iter f b x := he
  -- z = f^a x is periodic with period L = b - a ≥ 1
  have hper : iter f (b - a) (iter f a x) = iter f a x := by
    rw [← iter_add]; rw [show b - a + a = b from by omega]; exact he'.symm
  have hret : ∀ k, iter f (b-a) (iter f k (iter f a x)) = iter f k (iter f a x) := by
    intro k; rw [← iter_add, Nat.add_comm, iter_add, hper]
  refine ⟨fun i => ∃ k, i = iter f k (iter f a x), iter f a x, ⟨0, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro i ⟨k, rfl⟩; exact ⟨k + a, (iter_add f k a x).symm⟩
  · rintro i ⟨k, rfl⟩; exact ⟨k+1, rfl⟩
  · rintro i ⟨k, rfl⟩
    refine ⟨iter f (b-a-1) (iter f k (iter f a x)), ⟨b-a-1+k, (iter_add ..).symm⟩, ?_⟩
    have := hret k
    rw [show b - a = (b-a-1)+1 from by omega] at this; exact this
  · rintro i j ⟨k, rfl⟩ ⟨l, rfl⟩ h
    have h1 := hret k; have h2 := hret l
    rw [show b - a = (b-a-1)+1 from by omega, iter_add] at h1 h2
    have : iter f 1 (iter f k (iter f a x)) = iter f 1 (iter f l (iter f a x)) := h
    rw [← h1, ← h2, this]

/-- dimension two, on ℕ-coordinates -/
theorem two_dim {q} (G : Nat → Nat → Int) (hR : ∀ i, i < q → sumN q (fun j => G i j) = 0)
    (hC : ∀ j, j < q → sumN q (fun i => G i j) = 0) {i0 j0} (hi0 : i0 < q) (hj0 : j0 < q) (h0 : 0 < G i0 j0) :
    ∃ h : Nat → Nat → Int, (∀ i, i < q → sumN q (fun j => h i j) = 0) ∧ (∀ j, j < q → sumN q (fun i => h i j) = 0) ∧
      (∃ i j, i < q ∧ j < q ∧ h i j ≠ 0) ∧ (∀ i j, h i j ≠ 0 → G i j ≠ 0) ∧ ∀ i j, (h i j).natAbs ≤ 1 := by
  -- n i : a negative column in row i ;  p j : a positive row in column j
  have hn : ∀ i, ∃ j, (i < q ∧ (∃ j', j' < q ∧ 0 < G i j')) → j < q ∧ G i j < 0 := by
    intro i; by_cases h : i < q ∧ ∃ j', j' < q ∧ 0 < G i j'
    · obtain ⟨hi, j', hj', hp⟩ := h
      obtain ⟨j, hj, hneg⟩ := exists_neg (hR i hi) hj' hp; exact ⟨j, fun _ => ⟨hj, hneg⟩⟩
    · exact ⟨0, fun hh => absurd hh h⟩
  have hp : ∀ j, ∃ i, (j < q ∧ (∃ i', i' < q ∧ G i' j < 0)) → i < q ∧ 0 < G i j := by
    intro j; by_cases h : j < q ∧ ∃ i', i' < q ∧ G i' j < 0
    · obtain ⟨hi, j', hj', hp⟩ := h
      obtain ⟨j, hj, hneg⟩ := exists_pos (hC j hi) hj' hp; exact ⟨j, fun _ => ⟨hj, hneg⟩⟩
    · exact ⟨0, fun hh => absurd hh h⟩
  obtain ⟨n, hn⟩ := Classical.axiomOfChoice hn
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice hp
  let Good : Nat → Prop := fun i => i < q ∧ ∃ j', j' < q ∧ 0 < G i j'
  have good_step : ∀ i, Good i → n i < q ∧ G i (n i) < 0 ∧ Good (p (n i)) ∧ 0 < G (p (n i)) (n i) := by
    intro i hi
    obtain ⟨h1, h2⟩ := hn i hi
    obtain ⟨h3, h4⟩ := hp (n i) ⟨h1, i, hi.1, h2⟩
    exact ⟨h1, h2, ⟨h3, n i, h1, h4⟩, h4⟩
  let f : Nat → Nat := fun i => if p (n i) < q then p (n i) else 0
  have hf : ∀ i, i < q → f i < q := by intro i hi; simp only [f]; split <;> omega
  have hfg : ∀ i, Good i → f i = p (n i) := by
    intro i hi; have := (good_step i hi).2.2.1.1; simp [f, this]
  obtain ⟨C, y, hCy, hCiter, hCf, hCsurj, hCinj⟩ := exists_cycle hf hi0
  have hCG : ∀ i, C i → Good i := by
    intro i hi; obtain ⟨k, rfl⟩ := hCiter i hi
    clear hi
    induction k with
    | zero => exact ⟨hi0, j0, hj0, h0⟩
    | succ k ih => show Good (f _); rw [hfg _ ih]; exact (good_step _ ih).2.2.1
  classical
  let N : Nat → Nat → Prop := fun i j => C i ∧ j = n i
  let Q : Nat → Nat → Prop := fun i j => ∃ i', C i' ∧ n i' = j ∧ p j = i
  let h : Nat → Nat → Int := fun i j => (if Q i j then 1 else 0) + (- (if N i j then 1 else 0))
  have hNneg : ∀ i j, N i j → G i j < 0 := by rintro i j ⟨h1, rfl⟩; exact (good_step i (hCG i h1)).2.1
  have hQpos : ∀ i j, Q i j → 0 < G i j := by
    rintro i j ⟨i', h1, rfl, rfl⟩; exact (good_step i' (hCG i' h1)).2.2.2
  have hninj : ∀ i j, C i → C j → n i = n j → i = j := by
    intro i j hi hj he; apply hCinj i j hi hj; rw [hfg i (hCG i hi), hfg j (hCG j hj), he]
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · -- rows
    intro i hi
    show sumN q (fun j => (if Q i j then 1 else 0) + (- (if N i j then 1 else 0))) = 0
    rw [sumN_add, sumN_neg]
    by_cases hci : C i
    · have e1 : sumN q (fun j => if N i j then (1:Int) else 0) = 1 := by
        exact sumN_ind (good_step i (hCG i hci)).1 (fun j => N i j) (fun j => ⟨fun h => h.2, fun h => ⟨hci, h⟩⟩)
      obtain ⟨i', hi', hfi'⟩ := hCsurj i hci
      have hpi : p (n i') = i := by rw [← hfg i' (hCG i' hi')]; exact hfi'
      have e2 : sumN q (fun j => if Q i j then (1:Int) else 0) = 1 := by
        refine sumN_ind (good_step i' (hCG i' hi')).1 (fun j => Q i j) (fun j => ⟨?_, ?_⟩)
        · rintro ⟨i'', h1, h2, h3⟩
          have : i'' = i' := hCinj _ _ h1 hi' (by rw [hfi', hfg i'' (hCG _ h1), h2, h3])
          rw [← h2, this]
        · rintro rfl; exact ⟨i', hi', rfl, hpi⟩
      rw [e1, e2]; rfl
    · rw [sumN_zero (f := fun j => if N i j then (1:Int) else 0) (fun j _ => by simp [N, hci]),
        sumN_zero (f := fun j => if Q i j then (1:Int) else 0) (fun j _ => by
          have : ¬ Q i j := by
            rintro ⟨i', h1, h2, h3⟩; apply hci; rw [← h3, ← h2, ← hfg i' (hCG _ h1)]; exact hCf _ h1
          simp [this])]; rfl
  · -- columns
    intro j hj
    show sumN q (fun i => (if Q i j then 1 else 0) + (- (if N i j then 1 else 0))) = 0
    rw [sumN_add, sumN_neg]
    by_cases hj' : ∃ i', C i' ∧ n i' = j
    · obtain ⟨i', hi', hnj⟩ := hj'
      have g := good_step i' (hCG i' hi')
      have e1 : sumN q (fun i => if N i j then (1:Int) else 0) = 1 := by
        refine sumN_ind (hCG i' hi').1 (fun i => N i j) (fun i => ⟨?_, ?_⟩)
        · rintro ⟨h1, h2⟩; exact hninj i i' h1 hi' (by rw [hnj, h2])
        · rintro rfl; exact ⟨hi', hnj.symm⟩
      have e2 : sumN q (fun i => if Q i j then (1:Int) else 0) = 1 := by
        refine sumN_ind (p := p j) (by rw [← hnj]; exact g.2.2.1.1) (fun i => Q i j) (fun i => ⟨?_, ?_⟩)
        · rintro ⟨_, _, _, h3⟩; exact h3.symm
        · rintro rfl; exact ⟨i', hi', hnj, rfl⟩
      rw [e1, e2]; rfl
    · rw [sumN_zero (f := fun i => if N i j then (1:Int) else 0) (fun i _ => by
          have : ¬ N i j := by rintro ⟨h1, h2⟩; exact hj' ⟨i, h1, h2.symm⟩
          simp [this]),
        sumN_zero (f := fun i => if Q i j then (1:Int) else 0) (fun i _ => by
          have : ¬ Q i j := by rintro ⟨i', h1, h2, _⟩; exact hj' ⟨i', h1, h2⟩
          simp [this])]; rfl
  · have g := good_step y (hCG y hCy)
    refine ⟨y, n y, (hCG y hCy).1, g.1, ?_⟩
    have h1 : N y (n y) := ⟨hCy, rfl⟩
    have h2 : ¬ Q y (n y) := fun hh => by have := hQpos _ _ hh; have := g.2.1; omega
    simp [h, h1, h2]
  · intro i j hne
    by_cases h1 : N i j
    · have := hNneg i j h1; omega
    · by_cases h2 : Q i j
      · have := hQpos i j h2; omega
      · simp [h, h1, h2] at hne
  · intro i j; simp only [h]; split <;> split <;> decide

theorem le_two_unimodular {D q} (hD : D ≤ 2) {g : Arr D q} (hg : InKer g) (h0 : ∃ x, g x ≠ 0) :
    ∃ c : Arr D q, InKer c ∧ (∃ x, c x ≠ 0) ∧ (∀ x, c x ≠ 0 → g x ≠ 0) ∧ ∀ x, (c x).natAbs ≤ 1 := by
  -- it suffices to treat a positive entry (replace g by -g)
  obtain ⟨x0, hx0⟩ := h0
  have main : ∀ g : Arr D q, InKer g → 0 < g x0 →
      ∃ c : Arr D q, InKer c ∧ (∃ x, c x ≠ 0) ∧ (∀ x, c x ≠ 0 → g x ≠ 0) ∧ ∀ x, (c x).natAbs ≤ 1 := by
    intro g hg hpos
    match D, hD with
    | 0, _ =>
      exact ⟨fun _ => 1, fun i => i.elim0, ⟨x0, by simp⟩,
        fun x _ => by have : x = x0 := funext fun i => i.elim0
                      rw [this]; omega, fun _ => by simp⟩
    | 1, _ =>
      have hl := hg 0 x0
      rw [lineSum_eq] at hl
      obtain ⟨v, hv, hneg⟩ := exists_neg hl (x0 0).isLt (by simp [upd_same]; exact hpos)
      simp only [hv, dite_eq_left] at hneg
      let P := upd x0 0 ⟨v, hv⟩
      have hP : ∀ x : Pt 1 q, x = upd x0 0 (x 0) := by
        intro x; funext i; have : i = 0 := by omega
        subst this; simp [upd]
      have hPx : P 0 = ⟨v, hv⟩ := by simp [P, upd]
      have hne : x0 0 ≠ ⟨v, hv⟩ := by
        intro h; have : P = x0 := by rw [hP x0]; simp only [P]; rw [← h, upd_same]
        have h2 : g P < 0 := hneg
        rw [this] at h2; omega
      refine ⟨fun x => (if x 0 = x0 0 then 1 else 0) + (-(if x 0 = ⟨v, hv⟩ then 1 else 0)), ?_, ⟨x0, by simp [hne]⟩, ?_, ?_⟩
      · intro i x
        have : i = 0 := by omega
        subst this
        rw [lineSum_eq]
        have : sumN q (fun w => if h : w < q then ((if (upd x 0 ⟨w, h⟩) 0 = x0 0 then (1:Int) else 0) + (-(if (upd x 0 ⟨w, h⟩) 0 = ⟨v, hv⟩ then 1 else 0))) else 0)
            = sumN q (fun w => (if w = (x0 0).val then 1 else 0) + (- (if w = v then 1 else 0))) := by
          apply sumN_congr; intro w hw; simp [hw, upd, Fin.ext_iff]
        rw [this, sumN_add, sumN_neg, sumN_single _ _ _ (x0 0).isLt, sumN_single _ _ _ hv]; rfl
      · intro x hx
        by_cases h1 : x 0 = x0 0
        · have : x = x0 := by rw [hP x, h1, upd_same]
          rw [this]; omega
        · by_cases h2 : x 0 = ⟨v, hv⟩
          · have : x = P := by rw [hP x, h2]
            rw [this]; show g P ≠ 0; have : g P < 0 := hneg
            omega
          · simp [h1, h2] at hx
      · intro x; dsimp only; split <;> split <;> decide
    | 2, _ =>
      let mk : ∀ i j, i < q → j < q → Pt 2 q := fun i j hi hj => fun k => if k = 0 then ⟨i, hi⟩ else ⟨j, hj⟩
      have hmk : ∀ x : Pt 2 q, mk (x 0) (x 1) (x 0).isLt (x 1).isLt = x := by
        intro x; funext k
        by_cases hk : k = 0
        · subst hk; simp [mk]
        · have : k = 1 := by omega
          subst this; simp [mk]
      let G : Nat → Nat → Int := fun i j => if h : i < q ∧ j < q then g (mk i j h.1 h.2) else 0
      have hG : ∀ x : Pt 2 q, G (x 0) (x 1) = g x := by
        intro x; simp only [G, (x 0).isLt, (x 1).isLt, and_self, dite_eq_left]; rw [hmk]
      have u1 : ∀ i j v (hi : i < q) (hj : j < q) (hv : v < q), upd (mk i j hi hj) 1 ⟨v, hv⟩ = mk i v hi hv := by
        intro i j v hi hj hv; funext k
        by_cases hk : k = 0
        · subst hk; simp [mk, upd]
        · have : k = 1 := by omega
          subst this; simp [mk, upd]
      have u0 : ∀ i j v (hi : i < q) (hj : j < q) (hv : v < q), upd (mk i j hi hj) 0 ⟨v, hv⟩ = mk v j hv hj := by
        intro i j v hi hj hv; funext k
        by_cases hk : k = 0
        · subst hk; simp [mk, upd]
        · have : k = 1 := by omega
          subst this; simp [mk, upd]
      obtain ⟨h, hR, hC, ⟨i, j, hi, hj, hij⟩, hs, hb⟩ := two_dim G
        (by intro i hi
            have := hg 1 (mk i (x0 1) hi (x0 1).isLt); rw [lineSum_eq] at this; rw [← this]
            apply sumN_congr; intro v hv; simp only [hv, dite_eq_left, u1, G, hi, and_self])
        (by intro j hj
            have := hg 0 (mk (x0 0) j (x0 0).isLt hj); rw [lineSum_eq] at this; rw [← this]
            apply sumN_congr; intro v hv; simp only [hv, dite_eq_left, u0, G, hj, and_self])
        (x0 0).isLt (x0 1).isLt (by rw [hG]; exact hpos)
      refine ⟨fun x => h (x 0) (x 1), ?_, ⟨mk i j hi hj, by simpa [mk] using hij⟩, fun x hx => by rw [← hG]; exact hs _ _ hx, fun x => hb _ _⟩
      intro k x
      rw [lineSum_eq]
      by_cases hk : k = 0
      · subst hk; rw [← hC (x 1) (x 1).isLt]
        apply sumN_congr; intro v hv; simp [hv, upd]
      · have : k = 1 := by omega
        subst this; rw [← hR (x 0) (x 0).isLt]
        apply sumN_congr; intro v hv; simp [hv, upd]
  by_cases hs : 0 < g x0
  · exact main g hg hs
  · obtain ⟨c, h1, h2, h3, h4⟩ := main (fun x => (-1) * g x + 0 * g x) (hg.comb hg _ _) (by
      show 0 < (-1) * g x0 + 0 * g x0; omega)
    exact ⟨c, h1, h2, fun x hx h => h3 x hx (by show (-1) * g x + 0 * g x = 0; rw [h]; rfl), h4⟩

/-- in dimension ≤ 2 every circuit has H = m, so no circuit attains a ratio > 1 -/
theorem no_critical_le_two {D q} (hD : D ≤ 2) : ¬ ∃ g : Arr D q, Critical g := by
  rintro ⟨g, hg, H, m, hH, hm, he⟩
  obtain ⟨c, h1, h2, h3, h4⟩ := le_two_unimodular hD hg.1 hg.2.1
  have hb := ratio_bound hg h1 h2 h3 1 h4 hH hm
  have hp := hm.pos
  unfold rhoNum rhoDen at he
  split at he
  · omega
  · have : H * ((q-1)/2) ≤ m * ((q-1)/2) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.mul_comm ((q-1)/2) m] at he; omega

end HexMin

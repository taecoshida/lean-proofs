import HexMin.Defs
namespace HexMin

def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => sumN n f + f n

theorem sumN_congr {n f g} (h : ∀ x, x < n → f x = g x) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN]; rw [ih (fun x hx => h x (by omega)), h n (by omega)]

theorem sumN_zero {n f} (h : ∀ x, x < n → f x = 0) : sumN n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN]; rw [ih (fun x hx => h x (by omega)), h n (by omega)]; rfl

theorem sumN_add (n f g) : sumN n (fun x => f x + g x) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih]; omega

theorem sumN_mul (n) (c : Int) (f) : sumN n (fun x => c * f x) = c * sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN, ih, Int.mul_add]

theorem sumN_single (n p : Nat) (v : Int) (hp : p < n) : sumN n (fun x => if x = p then v else 0) = v := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumN]
    by_cases h : p = n
    · subst h; rw [sumN_zero (fun x hx => by simp; omega)]; simp
    · rw [ih (by omega), ite_eq_right (by omega)]; omega

theorem sumN_ext {n N f} (hN : n ≤ N) (h : ∀ x, n ≤ x → f x = 0) : sumN N f = sumN n f := by
  induction N with
  | zero => have : n = 0 := by omega
            subst this; rfl
  | succ N ih =>
    by_cases hn : n = N + 1
    · subst hn; rfl
    · simp only [sumN]; rw [ih (by omega), h N (by omega)]; omega

/-- a function supported on a duplicate-free list of points sums to the sum over that list -/
theorem sumN_list (n : Nat) : ∀ (l : List Nat) (f : Nat → Int), l.Nodup → (∀ p ∈ l, p < n) →
    (∀ x, x < n → f x ≠ 0 → x ∈ l) → sumN n f = (l.map f).sum := by
  intro l
  induction l with
  | nil => intro f _ _ h; simp; exact sumN_zero (fun x hx => Classical.byContradiction fun hh => by simpa using h x hx hh)
  | cons p l ih =>
    intro f hnd hlt hs
    rw [List.nodup_cons] at hnd
    have h1 : sumN n f = sumN n (fun x => (if x = p then f p else 0) + (if x = p then 0 else f x)) :=
      sumN_congr (fun x _ => by by_cases hx : x = p <;> simp [hx])
    rw [h1, sumN_add, sumN_single n p _ (hlt p (by simp)),
      ih (fun x => if x = p then 0 else f x) hnd.2 (fun q hq => hlt q (by simp [hq]))
        (fun x hx hne => by
          by_cases hxp : x = p
          · simp [hxp] at hne
          · simp [hxp] at hne
            have := hs x hx hne
            simpa [hxp] using this)]
    simp only [List.map_cons, List.sum_cons]
    congr 2
    apply List.map_congr_left
    intro a ha
    have : a ≠ p := fun h => hnd.1 (h ▸ ha)
    simp [this]

theorem finRange_sum {q : Nat} (f : Fin q → Int) :
    ((List.finRange q).map f).sum = sumN q (fun v => if h : v < q then f ⟨v, h⟩ else 0) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.finRange_succ_last]
    simp only [List.map_append, List.sum_append, List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sumN]
    have := ih (fun v => f v.castSucc)
    simp only [Function.comp_def]
    rw [this]
    congr 1
    · apply sumN_congr; intro x hx; simp [hx, Nat.lt_succ_of_lt hx]
    · simp [Fin.last]

theorem lineSum_eq {D q} (g : Arr D q) (i x) :
    lineSum g i x = sumN q (fun v => if h : v < q then g (upd x i ⟨v, h⟩) else 0) := finRange_sum _

theorem upd_same {D q} (x : Pt D q) (i) : upd x i (x i) = x := by
  funext j; unfold upd; split <;> simp_all

theorem upd_upd {D q} (x : Pt D q) (i v w) : upd (upd x i v) i w = upd x i w := by
  funext j; unfold upd; split <;> simp_all

theorem InKer.comb {D q} {g h : Arr D q} (hg : InKer g) (hh : InKer h) (a b : Int) :
    InKer (fun x => a * g x + b * h x) := by
  intro i x
  have h1 := hg i x; have h2 := hh i x
  rw [lineSum_eq] at *
  have : sumN q (fun v => if h' : v < q then a * g (upd x i ⟨v, h'⟩) + b * h (upd x i ⟨v, h'⟩) else 0)
     = sumN q (fun v => a * (if h' : v < q then g (upd x i ⟨v, h'⟩) else 0) + b * (if h' : v < q then h (upd x i ⟨v, h'⟩) else 0)) :=
    sumN_congr (fun v hv => by simp [hv])
  rw [this, sumN_add, sumN_mul, sumN_mul, h1, h2]; omega

/-- a kernel array supported inside a circuit is proportional to it -/
theorem IsCircuit.prop {D q} {g c : Arr D q} (hg : IsCircuit g) (hc : InKer c)
    (hs : ∀ x, c x ≠ 0 → g x ≠ 0) (x y) : g x * c y = c x * g y := by
  by_cases hx : g x = 0
  · have : c x = 0 := Classical.byContradiction fun h => hs x h hx
    simp [hx, this]
  · apply Classical.byContradiction; intro hne
    have key := hg.2.2 (fun z => g x * c z + (-(c x)) * g z) (hc.comb hg.1 _ _)
      ⟨y, by show g x * c y + -(c x) * g y ≠ 0; rw [Int.neg_mul]; omega⟩
      (fun z hz hgz => by
        have : c z = 0 := Classical.byContradiction fun h => hs z h hgz
        simp [this, hgz] at hz) x hx
    apply key
    show g x * c x + -(c x) * g x = 0
    rw [Int.neg_mul, Int.mul_comm (c x)]; omega

/-- if the support of a circuit contains a nonzero kernel array with entries of size ≤ B then H ≤ B m -/
theorem ratio_bound {D q} {g c : Arr D q} (hg : IsCircuit g) (hc : InKer c) (h0 : ∃ x, c x ≠ 0)
    (hs : ∀ x, c x ≠ 0 → g x ≠ 0) (B : Nat) (hB : ∀ x, (c x).natAbs ≤ B) {H m} (hH : HasMax g H) (hm : HasMin g m) :
    H ≤ B * m := by
  obtain ⟨⟨x, hx, rfl⟩, _⟩ := hH
  obtain ⟨⟨y, hy, rfl⟩, _⟩ := hm
  have hcy : c y ≠ 0 := hg.2.2 c hc h0 hs y hy
  have e := hg.prop hc hs x y
  have e' : (g x).natAbs * (c y).natAbs = (c x).natAbs * (g y).natAbs := by
    rw [← Int.natAbs_mul, ← Int.natAbs_mul, e]
  have h1 : 1 ≤ (c y).natAbs := by omega
  calc (g x).natAbs = (g x).natAbs * 1 := by omega
    _ ≤ (g x).natAbs * (c y).natAbs := Nat.mul_le_mul_left _ h1
    _ = (c x).natAbs * (g y).natAbs := e'
    _ ≤ B * (g y).natAbs := Nat.mul_le_mul_right _ (hB x)

theorem HasMin.pos {D q} {g : Arr D q} {m} (h : HasMin g m) : 0 < m := by
  obtain ⟨⟨x, hx, rfl⟩, _⟩ := h; omega

end HexMin

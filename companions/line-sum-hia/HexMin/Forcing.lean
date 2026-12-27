import HexMin.Sums
namespace HexMin

/-- one forcing step at `p` along axis `i`: every other support point of that line is already forced -/
def stepOk (q : Nat) (S Z : List (List Nat)) (i : Nat) (p : List Nat) : Bool :=
  decide (p.getD i q < q) && decide (i < p.length) &&
  (List.range q).all fun v => v == p.getD i q || !(S.contains (p.set i v)) || Z.contains (p.set i v)

/-- run a forcing order; `ok` is the admissibility test for lines -/
def forceOk (q : Nat) (ok : Nat → List Nat → Bool) (S : List (List Nat)) :
    List (Nat × List Nat) → List (List Nat) → Option (List (List Nat))
  | [], Z => some Z
  | (i, p) :: r, Z => if ok i p && stepOk q S Z i p then forceOk q ok S r (p :: Z) else none

theorem set_getD {p : List Nat} {i d : Nat} (h : i < p.length) : p.set i (p.getD i d) = p := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  rw [List.getElem_set]; split
  · subst_vars; simp [h]
  · rfl

theorem force_sound {q ok S} (f : List Nat → Int) (hS : ∀ p, f p ≠ 0 → p ∈ S)
    (hL : ∀ i p, ok i p = true → i < p.length → sumN q (fun v => f (p.set i v)) = 0) :
    ∀ (ord : List (Nat × List Nat)) (Z R : List (List Nat)), (∀ p ∈ Z, f p = 0) →
      forceOk q ok S ord Z = some R → ∀ p ∈ R, f p = 0 := by
  intro ord
  induction ord with
  | nil => intro Z R hZ h; simp [forceOk] at h; subst h; exact hZ
  | cons a r ih =>
    obtain ⟨i, p⟩ := a
    intro Z R hZ h
    simp only [forceOk] at h
    split at h
    case isFalse => cases h
    case isTrue hc =>
      rw [Bool.and_eq_true] at hc
      obtain ⟨hok, hst⟩ := hc
      simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', beq_iff_eq, List.contains_iff_mem] at hst
      obtain ⟨⟨hlt, hil⟩, hall⟩ := hst
      apply ih (p :: Z) R _ h
      intro p' hp'
      rcases List.mem_cons.1 hp' with rfl | h'
      · have hs := hL i p' hok hil
        have e : sumN q (fun v => f (p'.set i v)) = sumN q (fun v => if v = p'.getD i q then f p' else 0) := by
          apply sumN_congr; intro v hv
          by_cases hvp : v = p'.getD i q
          · rw [ite_eq_left hvp, hvp, set_getD hil]
          · rw [ite_eq_right hvp]
            rcases hall v hv with (h1 | h1) | h1
            · exact absurd h1 hvp
            · apply Classical.byContradiction; intro hne
              have := hS _ hne
              rw [← List.contains_iff_mem] at this; rw [this] at h1; cases h1
            · exact hZ _ h1
        rw [e, sumN_single _ _ _ hlt] at hs; exact hs
      · exact hZ p' h'

/-! ### explicit circuits given by a table -/

def look (T : List (List Nat × Int)) (p : List Nat) : Int :=
  match T with
  | [] => 0
  | (k, v) :: r => if k = p then v else look r p

theorem look_mem {T p} (h : look T p ≠ 0) : p ∈ T.map (·.1) := by
  induction T with
  | nil => simp [look] at h
  | cons a r ih =>
    obtain ⟨k, v⟩ := a
    simp only [look] at h
    split at h
    · simp_all
    · simp [ih h]

def key {D q} (x : Pt D q) : List Nat := (List.finRange D).map fun i => (x i).val

theorem key_length {D q} (x : Pt D q) : (key x).length = D := by simp [key]

theorem key_upd {D q} (x : Pt D q) (i : Fin D) (v : Fin q) : key (upd x i v) = (key x).set i.val v.val := by
  apply List.ext_getElem (by simp [key])
  intro n h1 h2
  simp only [key, List.getElem_map, List.getElem_finRange, List.getElem_set, upd]
  by_cases h : i.val = n
  · subst h; simp
  · have : ¬ (Fin.cast (by simp) (⟨n, by simpa [key] using h1⟩ : Fin (List.finRange D).length) : Fin D) = i := by
      intro hh; apply h; rw [← hh]; simp
    simp_all

theorem key_inj {D q} {x y : Pt D q} (h : key x = key y) : x = y := by
  funext i
  have h2 : (key x)[i.val]'(by simp [key]) = (key y)[i.val]'(by simp [key]) := by simp only [h]
  simp only [key, List.getElem_map, List.getElem_finRange] at h2
  apply Fin.ext; simpa using h2

/-- array on [q]^D given by a table -/
def tab (D q : Nat) (T : List (List Nat × Int)) : Arr D q := fun x => look T (key x)

/-- all line sums through table points vanish -/
def kerOk (D q : Nat) (T : List (List Nat × Int)) : Bool :=
  (T.map (·.1)).all fun p => (List.range D).all fun i => decide (sumN q (fun v => look T (p.set i v)) = 0)

theorem tab_ker {D q T} (h : kerOk D q T = true) : InKer (tab D q T) := by
  intro i x
  rw [lineSum_eq]
  have e : sumN q (fun v => if h : v < q then tab D q T (upd x i ⟨v, h⟩) else 0)
      = sumN q (fun v => look T ((key x).set i v)) :=
    sumN_congr (fun v hv => by simp [hv, tab, key_upd])
  rw [e]
  by_cases hz : ∀ v, v < q → look T ((key x).set i v) = 0
  · exact sumN_zero hz
  · have ⟨w, hw⟩ := Classical.not_forall.1 hz
    have ⟨hwq, hw⟩ := Classical.not_imp.1 hw
    have hm := look_mem hw
    simp only [kerOk, List.all_eq_true, decide_eq_true_eq] at h
    have := h _ hm i.val (List.mem_range.2 i.isLt)
    simpa [List.set_set] using this

/-- full certificate for a circuit: table is a kernel array, `p0` carries value ±1,
    and zero-forcing from `p0` along lines reaches the whole support -/
def circOk (D q : Nat) (T : List (List Nat × Int)) (p0 : List Nat) (ord : List (Nat × List Nat)) : Bool :=
  kerOk D q T && decide (look T p0 = 1) && (T.all fun a => a.1.length == D && a.1.all (· < q)) && decide (p0.length = D) && p0.all (· < q) &&
  match forceOk q (fun i p => decide (i < D) && decide (p.length = D) && p.all (· < q)) (T.map (·.1)) ord [p0] with
  | none => false
  | some R => (T.map (·.1)).all fun p => R.contains p

def ofKey (D q : Nat) (p : List Nat) (h : p.length = D) (h2 : ∀ a ∈ p, a < q) : Pt D q :=
  fun i => ⟨p[i.val]'(by omega), h2 _ (List.getElem_mem _)⟩

theorem key_ofKey {D q p h h2} : key (ofKey D q p h h2) = p := by
  apply List.ext_getElem (by simp [key, h])
  intro n h1 h3; simp [key, ofKey]

theorem tab_circuit {D q T p0 ord} (h : circOk D q T p0 ord = true) : IsCircuit (tab D q T) := by
  simp only [circOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hk, hp⟩, hT⟩, hl⟩, hq⟩, hf⟩ := h
  have hq' : ∀ a ∈ p0, a < q := by simpa using hq
  have hker := tab_ker hk
  let P : Pt D q := ofKey D q p0 hl hq'
  have hP : tab D q T P = 1 := by show look T (key P) = 1; rw [key_ofKey]; exact hp
  refine ⟨hker, ⟨P, by rw [hP]; decide⟩, ?_⟩
  intro h hh hne hs x hx
  -- k = h - h(P) g is forced to vanish
  let k : Arr D q := fun x => 1 * h x + (-(h P)) * tab D q T x
  have kker : InKer k := hh.comb hker _ _
  have ksupp : ∀ x, k x ≠ 0 → tab D q T x ≠ 0 := by
    intro x hx h0; apply hx
    have : h x = 0 := Classical.byContradiction fun hn => hs x hn h0
    show 1 * h x + -(h P) * tab D q T x = 0; rw [this, h0]; omega
  let f : List Nat → Int := fun p => if hh : p.length = D ∧ ∀ a ∈ p, a < q then k (ofKey D q p hh.1 hh.2) else 0
  have fkey : ∀ x : Pt D q, f (key x) = k x := by
    intro x
    have h1 : (key x).length = D ∧ ∀ a ∈ key x, a < q := ⟨key_length x, by
      intro a ha; simp only [key, List.mem_map] at ha; obtain ⟨i, _, rfl⟩ := ha; exact (x i).isLt⟩
    simp only [f, dite_eq_left h1]; congr 1; exact key_inj key_ofKey
  have kz : ∀ x, k x = 0 := by
    split at hf
    case h_1 => cases hf
    case h_2 R hR =>
      have hR0 := force_sound (q := q) (S := T.map (·.1)) f
        (by intro p hp
            simp only [f] at hp; split at hp
            case isFalse => exact absurd rfl hp
            case isTrue hh => have := look_mem (ksupp _ hp); rwa [key_ofKey] at this)
        (by intro i p hok hi
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
            obtain ⟨⟨hiD, hpl⟩, hpq⟩ := hok
            have hpq' : ∀ a ∈ p, a < q := by simpa using hpq
            have := kker ⟨i, hiD⟩ (ofKey D q p hpl hpq')
            rw [lineSum_eq] at this; rw [← this]
            apply sumN_congr; intro v hv
            simp only [hv, dite_eq_left, ← fkey, key_upd, key_ofKey])
        ord [p0] R
        (by intro p hp; simp only [List.mem_singleton] at hp; subst hp
            have : p = key P := key_ofKey.symm
            rw [this, fkey]; show 1 * h P + -(h P) * tab D q T P = 0; rw [hP]; omega) hR
      intro x
      apply Classical.byContradiction; intro hne
      have hm := look_mem (ksupp x hne)
      have : (key x) ∈ R := by
        have := (List.all_eq_true.1 hf) _ hm; simpa using this
      exact hne (by rw [← fkey]; exact hR0 _ this)
  have hval : ∀ x, h x = h P * tab D q T x := by
    intro x; have := kz x
    have e : 1 * h x + -(h P) * tab D q T x = 0 := this
    rw [Int.neg_mul] at e; omega
  have hP0 : h P ≠ 0 := by
    intro h0; obtain ⟨y, hy⟩ := hne; apply hy; rw [hval, h0]; simp
  rw [hval]; exact Int.mul_ne_zero hP0 hx

/-- numeric data H, m of a table array -/
theorem tab_maxmin {D q T} (H m : Nat) (pH pm : List Nat)
    (h : ((T.all fun a => decide (a.2.natAbs ≤ H ∧ m ≤ a.2.natAbs)) &&
      decide (pH.length = D ∧ pm.length = D ∧ (∀ a ∈ pH, a < q) ∧ (∀ a ∈ pm, a < q) ∧ 0 < m ∧ m ≤ H ∧
       (look T pH).natAbs = H ∧ (look T pm).natAbs = m)) = true) :
    HasMax (tab D q T) H ∧ HasMin (tab D q T) m := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hT, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hb : ∀ p, look T p ≠ 0 → (look T p).natAbs ≤ H ∧ m ≤ (look T p).natAbs := by
    clear h7 h8
    induction T with
    | nil => intro p hp; simp [look] at hp
    | cons a r ih =>
      obtain ⟨k, v⟩ := a
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hT
      intro p hp; simp only [look] at hp ⊢; split
      · exact hT.1
      · rename_i hne; rw [ite_eq_right hne] at hp; exact ih hT.2 p hp
  refine ⟨⟨⟨ofKey D q pH h1 h3, ?_, ?_⟩, ?_⟩, ⟨⟨ofKey D q pm h2 h4, ?_, ?_⟩, ?_⟩⟩
  · show look T (key _) ≠ 0; rw [key_ofKey]; omega
  · show (look T (key _)).natAbs = H; rw [key_ofKey]; exact h7
  · intro x; by_cases h0 : look T (key x) = 0
    · show (look T (key x)).natAbs ≤ H; rw [h0]; simp
    · exact (hb _ h0).1
  · show look T (key _) ≠ 0; rw [key_ofKey]; omega
  · show (look T (key _)).natAbs = m; rw [key_ofKey]; exact h8
  · intro x hx; exact (hb _ hx).2

end HexMin

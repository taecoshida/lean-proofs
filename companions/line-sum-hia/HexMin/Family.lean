import HexMin.FamData
/-! The inductive family: for every r ≥ 2 a critical circuit in [2r+1]^3 with entries ±r, ±(r+1). -/
namespace HexMin

/-- special lines (the hexagon a0 b0 c0 a1 b1 c1), by direction -/
abbrev spX (y z : Nat) : Prop := (y = 0 ∧ z = 0) ∨ (y = 1 ∧ z = 1)
abbrev spY (x z : Nat) : Prop := (x = 0 ∧ z = 1) ∨ (x = 1 ∧ z = 0)
abbrev spZ (x y : Nat) : Prop := (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1)

abbrev Fn := Nat → Nat → Nat → Int

structure LineSums (n : Nat) (v : Int) (g : Fn) : Prop where
  X : ∀ y z, sumN n (fun x => g x y z) = if spX y z then v else 0
  Y : ∀ x z, sumN n (fun y => g x y z) = if spY x z then v else 0
  Z : ∀ x y, sumN n (fun z => g x y z) = if spZ x y then v else 0

structure Good (n r : Nat) (g1 g2 : Fn) (a b c a' b' c' : Nat) : Prop where
  bd1 : ∀ x y z, g1 x y z ≠ 0 → x < n ∧ y < n ∧ z < n
  bd2 : ∀ x y z, g2 x y z ≠ 0 → x < n ∧ y < n ∧ z < n
  v1 : ∀ x y z, g1 x y z = 0 ∨ g1 x y z = 1 ∨ g1 x y z = -1
  v2 : ∀ x y z, g2 x y z = 0 ∨ g2 x y z = 1 ∨ g2 x y z = -1
  dj : ∀ x y z, g1 x y z = 0 ∨ g2 x y z = 0
  s1 : LineSums n r g1
  s2 : LineSums n (-(r + 1)) g2
  ma : 2 ≤ a ∧ a < n ∧ 2 ≤ b ∧ b < n ∧ 2 ≤ c ∧ c < n
  ma' : 2 ≤ a' ∧ a' < n ∧ 2 ≤ b' ∧ b' < n ∧ 2 ≤ c' ∧ c' < n
  mne : a ≠ a' ∧ b ≠ b' ∧ c ≠ c'
  t1 : g1 a b c = -1
  t2 : g2 a' b' c' = 1
  rigid : ∀ h : Fn, (∀ x y z, h x y z ≠ 0 → g1 x y z ≠ 0 ∨ g2 x y z ≠ 0) →
    (∀ y z, ¬ spX y z → sumN n (fun x => h x y z) = 0) →
    (∀ x z, ¬ spY x z → sumN n (fun y => h x y z) = 0) →
    (∀ x y, ¬ spZ x y → sumN n (fun z => h x y z) = 0) →
    h a b c = 0 → h a' b' c' = 0 → ∀ x y z, h x y z = 0

/-! ### base case r = 2 -/
def tf (T : List (List Nat × Int)) : Fn := fun x y z => look T [x, y, z]

def bdOk (n : Nat) (T : List (List Nat × Int)) : Bool :=
  T.all fun a => match a.1 with
    | [x, y, z] => decide (x < n) && decide (y < n) && decide (z < n) && (a.2 == 1 || a.2 == -1)
    | _ => false

theorem bdOk_bd {n T} (h : bdOk n T = true) {x y z} (hne : look T [x,y,z] ≠ 0) : x < n ∧ y < n ∧ z < n := by
  have hm := look_mem hne
  simp only [List.mem_map] at hm
  obtain ⟨⟨k, v⟩, hk, hkk⟩ := hm
  have := (List.all_eq_true.1 h) _ hk
  simp only at hkk; subst hkk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2⟩

theorem bdOk_val {n T} (h : bdOk n T = true) (p) : look T p = 0 ∨ look T p = 1 ∨ look T p = -1 := by
  induction T with
  | nil => exact .inl rfl
  | cons a r ih =>
    obtain ⟨k, v⟩ := a
    simp only [bdOk, List.all_cons, Bool.and_eq_true] at h
    simp only [look]; split
    · have h1 := h.1; split at h1
      · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1; exact .inr h1.2
      · cases h1
    · exact ih h.2

def lsOk (n : Nat) (v : Int) (T : List (List Nat × Int)) : Bool :=
  (List.range n).all fun p => (List.range n).all fun r =>
    decide (sumN n (fun x => look T [x,p,r]) = if spX p r then v else 0) &&
    decide (sumN n (fun y => look T [p,y,r]) = if spY p r then v else 0) &&
    decide (sumN n (fun z => look T [p,r,z]) = if spZ p r then v else 0)

theorem lsOk_sums {n v T} (hn : 2 ≤ n) (hb : bdOk n T = true) (h : lsOk n v T = true) : LineSums n v (tf T) := by
  have hin : ∀ p r, p < n → r < n → _ := fun p r hp hr =>
    (List.all_eq_true.1 ((List.all_eq_true.1 h) p (List.mem_range.2 hp))) r (List.mem_range.2 hr)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
  constructor
  · intro p r; by_cases hh : p < n ∧ r < n
    · exact (hin p r hh.1 hh.2).1.1
    · rw [ite_eq_right (by unfold spX; omega)]
      exact sumN_zero fun x _ => Classical.byContradiction fun hne => hh ⟨(bdOk_bd hb hne).2.1, (bdOk_bd hb hne).2.2⟩
  · intro p r; by_cases hh : p < n ∧ r < n
    · exact (hin p r hh.1 hh.2).1.2
    · rw [ite_eq_right (by unfold spY; omega)]
      exact sumN_zero fun x _ => Classical.byContradiction fun hne => hh ⟨(bdOk_bd hb hne).1, (bdOk_bd hb hne).2.2⟩
  · intro p r; by_cases hh : p < n ∧ r < n
    · exact (hin p r hh.1 hh.2).2
    · rw [ite_eq_right (by unfold spZ; omega)]
      exact sumN_zero fun x _ => Classical.byContradiction fun hne => hh ⟨(bdOk_bd hb hne).1, (bdOk_bd hb hne).2.1⟩

/-- apply a ternary function to a coordinate list -/
def ap (h : Fn) : List Nat → Int
  | [x, y, z] => h x y z
  | _ => 0

/-- non-special lines -/
def nsp (i : Nat) (p : List Nat) : Bool :=
  match i, p with
  | 0, [_, y, z] => decide (¬ spX y z)
  | 1, [x, _, z] => decide (¬ spY x z)
  | 2, [x, y, _] => decide (¬ spZ x y)
  | _, _ => false

theorem base_bd : bdOk 5 B1 = true ∧ bdOk 5 B2 = true := by decide +kernel
theorem base_ls : lsOk 5 2 B1 = true ∧ lsOk 5 (-3) B2 = true := by decide +kernel
theorem base_dj : (B1.all fun a => look B2 a.1 == 0) = true := by decide +kernel
theorem base_force : ∃ R, forceOk 5 nsp (B1.map (·.1) ++ B2.map (·.1)) BO [[3,4,4],[2,3,2]] = some R ∧
    ((B1.map (·.1) ++ B2.map (·.1)).all fun p => R.contains p) = true :=
  ⟨(forceOk 5 nsp (B1.map (·.1) ++ B2.map (·.1)) BO [[3,4,4],[2,3,2]]).getD [], by decide +kernel, by decide +kernel⟩

theorem base_good : Good 5 2 (tf B1) (tf B2) 3 4 4 2 3 2 where
  bd1 := fun _ _ _ h => bdOk_bd base_bd.1 h
  bd2 := fun _ _ _ h => bdOk_bd base_bd.2 h
  v1 := fun _ _ _ => bdOk_val base_bd.1 _
  v2 := fun _ _ _ => bdOk_val base_bd.2 _
  dj := by
    intro x y z
    by_cases h : look B1 [x,y,z] = 0
    · exact .inl h
    · have hm := look_mem h
      simp only [List.mem_map] at hm
      obtain ⟨a, ha, hk⟩ := hm
      have := (List.all_eq_true.1 base_dj) a ha
      rw [hk] at this; exact .inr (show look B2 [x,y,z] = 0 by simpa using this)
  s1 := lsOk_sums (by decide) base_bd.1 base_ls.1
  s2 := lsOk_sums (by decide) base_bd.2 base_ls.2
  ma := by decide
  ma' := by decide
  mne := by decide
  t1 := by decide +kernel
  t2 := by decide +kernel
  rigid := by
    intro h hs hX hY hZ h1 h2
    obtain ⟨R, hR, hcov⟩ := base_force
    have key := force_sound (q := 5) (S := B1.map (·.1) ++ B2.map (·.1)) (ap h)
      (by intro p hp
          match p, hp with
          | [x,y,z], hp =>
            rcases hs x y z hp with h | h
            · exact List.mem_append_left _ (look_mem h)
            · exact List.mem_append_right _ (look_mem h))
      (by intro i p hok _
          match i, p, hok with
          | 0, [x,y,z], hok => exact hX y z (of_decide_eq_true hok)
          | 1, [x,y,z], hok => exact hY x z (of_decide_eq_true hok)
          | 2, [x,y,z], hok => exact hZ x y (of_decide_eq_true hok))
      BO _ R (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                 rcases hp with rfl | rfl
                 · exact h1
                 · exact h2) hR
    intro x y z
    apply Classical.byContradiction; intro hne
    have hm : [x,y,z] ∈ B1.map (·.1) ++ B2.map (·.1) := by
      rcases hs x y z hne with h | h
      · exact List.mem_append_left _ (look_mem h)
      · exact List.mem_append_right _ (look_mem h)
    exact hne (key [x,y,z] (List.contains_iff_mem.1 ((List.all_eq_true.1 hcov) _ hm)))

/-! ### the step r → r+1 -/

/-- symbol of a coordinate: 0,1 hexagon, 2,3 markers, 4,5 new vertices n, n+1, 6 anything else -/
def code (a a' n x : Nat) : Nat :=
  if x = 0 then 0 else if x = 1 then 1 else if x = a then 2 else if x = a' then 3 else if x = n then 4 else if x = n+1 then 5 else 6

def val (a a' n s : Nat) : Nat :=
  if s = 0 then 0 else if s = 1 then 1 else if s = 2 then a else if s = 3 then a' else if s = 4 then n else n+1

structure CodeOk (a a' n : Nat) : Prop where
  h1 : 2 ≤ a ∧ a < n
  h2 : 2 ≤ a' ∧ a' < n
  h3 : a ≠ a'

theorem code_val {a a' n} (h : CodeOk a a' n) {s} (hs : s < 6) : code a a' n (val a a' n s) = s := by
  obtain ⟨h1, h2, h3⟩ := h
  match s, hs with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp [val, code]; try grind

theorem val_code {a a' n x} (hx : code a a' n x ≠ 6) : val a a' n (code a a' n x) = x := by
  unfold code at *; grind [val]

theorem code_le {a a' n x} : code a a' n x ≤ 6 := by unfold code; grind
theorem code_lt {a a' n x} (h : CodeOk a a' n) (hx : code a a' n x ≠ 6) : x < n + 2 := by
  obtain ⟨h1, h2, h3⟩ := h; unfold code at hx; grind
theorem code_old {a a' n x} (h : x < n) : code a a' n x ≠ 4 ∧ code a a' n x ≠ 5 := by unfold code; grind
theorem code_new {a a' n x} (hc : CodeOk a a' n) (h : n ≤ x) : 4 ≤ code a a' n x := by
  obtain ⟨h1, h2, h3⟩ := hc; unfold code; grind
theorem val_new {a a' n s} (h : 4 ≤ s) : n ≤ val a a' n s := by unfold val; grind
theorem code_eq0 {a a' n x} : code a a' n x = 0 ↔ x = 0 := by unfold code; grind
theorem code_eq1 {a a' n x} : code a a' n x = 1 ↔ x = 1 := by unfold code; grind
theorem code_eq2 {a a' n x} (hc : CodeOk a a' n) : code a a' n x = 2 ↔ x = a := by obtain ⟨h1, h2, h3⟩ := hc; unfold code; grind
theorem code_eq3 {a a' n x} (hc : CodeOk a a' n) : code a a' n x = 3 ↔ x = a' := by obtain ⟨h1, h2, h3⟩ := hc; unfold code; grind

/-- a function supported on the six named coordinates -/
theorem sum_sym {a a' n} (h : CodeOk a a' n) (f : Nat → Int) (hf : ∀ x, x < n + 2 → f x ≠ 0 → code a a' n x ≠ 6) :
    sumN (n+2) f = sumN 6 (fun s => f (val a a' n s)) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [sumN_list (n+2) [0,1,a,a',n,n+1] f (by simp; omega) (by simp; omega)
    (by intro x hx hne; have := hf x hx hne; unfold code at this; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind)]
  simp [sumN, val]; omega

/-! finite facts about the symbolic tables, checked by the kernel -/
def isOld (s : Nat) : Bool := s != 4 && s != 5
theorem T_bd : bdOk 6 T1 = true ∧ bdOk 6 T2 = true := by decide +kernel
theorem T_ls : ((List.range 7).all fun p => (List.range 7).all fun r =>
    decide (sumN 6 (fun x => look T1 [x,p,r]) = if spX p r then 1 else 0) &&
    decide (sumN 6 (fun x => look T1 [p,x,r]) = if spY p r then 1 else 0) &&
    decide (sumN 6 (fun x => look T1 [p,r,x]) = if spZ p r then 1 else 0) &&
    decide (sumN 6 (fun x => look T2 [x,p,r]) = if spX p r then -1 else 0) &&
    decide (sumN 6 (fun x => look T2 [p,x,r]) = if spY p r then -1 else 0) &&
    decide (sumN 6 (fun x => look T2 [p,r,x]) = if spZ p r then -1 else 0)) = true := by decide +kernel
theorem T_old : ((List.range 7).all fun s => (List.range 7).all fun t => (List.range 7).all fun u =>
    (!(isOld s && isOld t && isOld u) ||
      (decide (look T1 [s,t,u] = if s = 2 ∧ t = 2 ∧ u = 2 then 1 else 0) &&
       decide (look T2 [s,t,u] = if s = 3 ∧ t = 3 ∧ u = 3 then -1 else 0))) &&
    (look T1 [s,t,u] == 0 || look T2 [s,t,u] == 0)) = true := by decide +kernel

/-- symbolic lines with a new fixed coordinate -/
def okS (i : Nat) (p : List Nat) : Bool :=
  match i, p with
  | 0, [_, y, z] => decide (y < 6 ∧ z < 6 ∧ (4 ≤ y ∨ 4 ≤ z))
  | 1, [x, _, z] => decide (x < 6 ∧ z < 6 ∧ (4 ≤ x ∨ 4 ≤ z))
  | 2, [x, y, _] => decide (x < 6 ∧ y < 6 ∧ (4 ≤ x ∨ 4 ≤ y))
  | _, _ => false

def newPts : List (List Nat) := (T1.map (·.1) ++ T2.map (·.1)).filter fun p => p.any (4 ≤ ·)

theorem T_force : ∃ R, forceOk 6 okS newPts SO [[2,2,4],[3,3,5]] = some R ∧ (newPts.all fun p => R.contains p) = true :=
  ⟨(forceOk 6 okS newPts SO [[2,2,4],[3,3,5]]).getD [], by decide +kernel, by decide +kernel⟩

section step
variable {n r : Nat} {g1 g2 : Fn} {a b c a' b' c' : Nat}

def ext (T : List (List Nat × Int)) (n a b c a' b' c' : Nat) (g : Fn) : Fn :=
  fun x y z => g x y z + look T [code a a' n x, code b b' n y, code c c' n z]

theorem ls_step (ca : CodeOk a a' n) (cb : CodeOk b b' n) (cc : CodeOk c c' n) {v e : Int} {T g}
    (hb : ∀ x y z, g x y z ≠ 0 → x < n ∧ y < n ∧ z < n) (hs : LineSums n v g) (hT : bdOk 6 T = true)
    (hl : ∀ p r, p < 7 → r < 7 → sumN 6 (fun x => look T [x,p,r]) = (if spX p r then e else 0) ∧
      sumN 6 (fun x => look T [p,x,r]) = (if spY p r then e else 0) ∧ sumN 6 (fun x => look T [p,r,x]) = (if spZ p r then e else 0)) :
    LineSums (n+2) (v + e) (ext T n a b c a' b' c' g) := by
  constructor
  · intro y z; unfold ext
    rw [sumN_add, sumN_ext (n := n) (by omega) (fun x hx => Classical.byContradiction fun h => by have := hb x y z h; omega), hs.X,
      sum_sym ca _ (fun x _ hne => by have := (bdOk_bd hT hne).1; omega),
      sumN_congr (g := fun s => look T [s, code b b' n y, code c c' n z]) (fun s hs => by rw [code_val ca hs]),
      (hl _ _ (Nat.lt_succ_of_le code_le) (Nat.lt_succ_of_le code_le)).1]
    simp only [spX, code_eq0, code_eq1]; split <;> omega
  · intro x z; unfold ext
    rw [sumN_add, sumN_ext (n := n) (by omega) (fun y hy => Classical.byContradiction fun h => by have := hb x y z h; omega), hs.Y,
      sum_sym cb _ (fun y _ hne => by have := (bdOk_bd hT hne).2.1; omega),
      sumN_congr (g := fun s => look T [code a a' n x, s, code c c' n z]) (fun s hs => by rw [code_val cb hs]),
      (hl _ _ (Nat.lt_succ_of_le code_le) (Nat.lt_succ_of_le code_le)).2.1]
    simp only [spY, code_eq0, code_eq1]; split <;> omega
  · intro x y; unfold ext
    rw [sumN_add, sumN_ext (n := n) (by omega) (fun z hz => Classical.byContradiction fun h => by have := hb x y z h; omega), hs.Z,
      sum_sym cc _ (fun z _ hne => by have := (bdOk_bd hT hne).2.2; omega),
      sumN_congr (g := fun s => look T [code a a' n x, code b b' n y, s]) (fun s hs => by rw [code_val cc hs]),
      (hl _ _ (Nat.lt_succ_of_le code_le) (Nat.lt_succ_of_le code_le)).2.2]
    simp only [spZ, code_eq0, code_eq1]; split <;> omega

theorem isOld_code {a a' n x} (h : x < n) : isOld (code a a' n x) = true := by
  have := code_old (a := a) (a' := a') h; simp [isOld, this]

theorem step_good (G : Good n r g1 g2 a b c a' b' c') :
    Good (n+2) (r+1) (ext T1 n a b c a' b' c' g1) (ext T2 n a b c a' b' c' g2) a b n a' b' (n+1) := by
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
  have cn4 : code c c' n n = 4 := by have := cc.h1; have := cc.h2; unfold code; grind
  have cn5 : code c c' n (n+1) = 5 := by have := cc.h1; have := cc.h2; unfold code; grind
  refine ⟨bdN T1 T_bd.1 g1 G.bd1, bdN T2 T_bd.2 g2 G.bd2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- values of class 1
    intro x y z
    by_cases h : x < n ∧ y < n ∧ z < n
    · have o := (old x y z h.1 h.2.1 h.2.2).1
      simp only [ext, o]; split
      · rename_i hh; obtain ⟨rfl, rfl, rfl⟩ := hh; have := G.t1; omega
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
      · obtain ⟨rfl, rfl, rfl⟩ := h1; have := G.t1; simp only [and_self, ite_true]; omega
      · by_cases h2 : x = a' ∧ y = b' ∧ z = c'
        · obtain ⟨rfl, rfl, rfl⟩ := h2; have := G.t2; simp only [and_self, ite_true]; omega
        · rw [ite_eq_right h1, ite_eq_right h2]; omega
    · simp only [ext, new1 x y z h, new2 x y z h, Int.zero_add]; exact (told x y z).2
  · have := ls_step ca cb cc (e := 1) G.bd1 G.s1 T_bd.1 (fun p r hp hr => ⟨(hls p r hp hr).1.1.1.1.1, (hls p r hp hr).1.1.1.1.2, (hls p r hp hr).1.1.1.2⟩)
    have e : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
    rw [e]; exact this
  · have := ls_step ca cb cc (e := -1) G.bd2 G.s2 T_bd.2 (fun p r hp hr => ⟨(hls p r hp hr).1.1.2, (hls p r hp hr).1.2, (hls p r hp hr).2⟩)
    have e : -(((r + 1 : Nat) : Int) + 1) = -((r : Int) + 1) + -1 := by omega
    rw [e]; exact this
  · have := G.ma; omega
  · have := G.ma'; omega
  · exact ⟨G.mne.1, G.mne.2.1, by omega⟩
  · show g1 a b n + look T1 [code a a' n a, code b b' n b, code c c' n n] = -1
    rw [new1 a b n (by omega), (code_eq2 ca).2 rfl, (code_eq2 cb).2 rfl, cn4]; decide +kernel
  · show g2 a' b' (n+1) + look T2 [code a a' n a', code b b' n b', code c c' n (n+1)] = 1
    rw [new2 a' b' (n+1) (by omega), (code_eq3 ca).2 rfl, (code_eq3 cb).2 rfl, cn5]; decide +kernel
  · -- rigidity
    intro h hs hX hY hZ h1 h2
    -- a nonzero value at a point with a new coordinate comes from the tables
    have hnew : ∀ x y z, ¬ (x < n ∧ y < n ∧ z < n) → h x y z ≠ 0 →
        code a a' n x < 6 ∧ code b b' n y < 6 ∧ code c c' n z < 6 ∧
        [code a a' n x, code b b' n y, code c c' n z] ∈ newPts := by
      intro x y z hn hne
      have hany : ([code a a' n x, code b b' n y, code c c' n z].any (4 ≤ ·)) = true := by
        simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
        by_cases hx : x < n
        · by_cases hy : y < n
          · exact .inr (.inr (code_new cc (by omega)))
          · exact .inr (.inl (code_new cb (by omega)))
        · exact .inl (code_new ca (by omega))
      rcases hs x y z hne with hh | hh
      · simp only [ext, new1 x y z hn, Int.zero_add] at hh
        have := bdT T1 T_bd.1 x y z hh
        exact ⟨this.1, this.2.1, this.2.2, List.mem_filter.2 ⟨List.mem_append_left _ (look_mem hh), hany⟩⟩
      · simp only [ext, new2 x y z hn, Int.zero_add] at hh
        have := bdT T2 T_bd.2 x y z hh
        exact ⟨this.1, this.2.1, this.2.2, List.mem_filter.2 ⟨List.mem_append_right _ (look_mem hh), hany⟩⟩
    -- the symbolic copy of h on new points
    let hs' : Fn := fun s t u => if s < 6 ∧ t < 6 ∧ u < 6 ∧ (4 ≤ s ∨ 4 ≤ t ∨ 4 ≤ u) then h (val a a' n s) (val b b' n t) (val c c' n u) else 0
    have notold : ∀ s t u, (4 ≤ s ∨ 4 ≤ t ∨ 4 ≤ u) → ¬ (val a a' n s < n ∧ val b b' n t < n ∧ val c c' n u < n) := by
      intro s t u h4 hh
      rcases h4 with h4 | h4 | h4
      · have := val_new (a := a) (a' := a') (n := n) h4; omega
      · have := val_new (a := b) (a' := b') (n := n) h4; omega
      · have := val_new (a := c) (a' := c') (n := n) h4; omega
    obtain ⟨R, hR, hcov⟩ := T_force
    have key := force_sound (q := 6) (S := newPts) (ap hs')
      (by intro p hp
          match p, hp with
          | [s,t,u], hp =>
            simp only [ap, hs'] at hp
            split at hp
            case isFalse => exact absurd rfl hp
            case isTrue hc =>
              have := (hnew _ _ _ (notold s t u hc.2.2.2) hp).2.2.2
              rwa [code_val ca hc.1, code_val cb hc.2.1, code_val cc hc.2.2.1] at this)
      (by intro i p hok _
          match i, p, hok with
          | 0, [s,t,u], hok =>
            simp only [okS, decide_eq_true_eq] at hok
            have hno : ∀ x, ¬ (x < n ∧ val b b' n t < n ∧ val c c' n u < n) := by
              intro x hh; rcases hok.2.2 with h4 | h4
              · have := val_new (a := b) (a' := b') (n := n) h4; omega
              · have := val_new (a := c) (a' := c') (n := n) h4; omega
            have := hX (val b b' n t) (val c c' n u) (by have := hno 0; have := G.ma; unfold spX; omega)
            rw [sum_sym ca _ (fun x _ hne => by have := (hnew _ _ _ (hno x) hne).1; omega)] at this
            rw [← this]; apply sumN_congr; intro v hv
            simp only [List.set_cons_zero, ap, hs']; rw [ite_eq_left ⟨hv, hok.1, hok.2.1, by omega⟩]
          | 1, [s,t,u], hok =>
            simp only [okS, decide_eq_true_eq] at hok
            have hno : ∀ x, ¬ (val a a' n s < n ∧ x < n ∧ val c c' n u < n) := by
              intro x hh; rcases hok.2.2 with h4 | h4
              · have := val_new (a := a) (a' := a') (n := n) h4; omega
              · have := val_new (a := c) (a' := c') (n := n) h4; omega
            have := hY (val a a' n s) (val c c' n u) (by have := hno 0; have := G.ma; unfold spY; omega)
            rw [sum_sym cb _ (fun x _ hne => by have := (hnew _ _ _ (hno x) hne).2.1; omega)] at this
            rw [← this]; apply sumN_congr; intro v hv
            simp only [List.set_cons_zero, List.set_cons_succ, ap, hs']; rw [ite_eq_left ⟨hok.1, hv, hok.2.1, by omega⟩]
          | 2, [s,t,u], hok =>
            simp only [okS, decide_eq_true_eq] at hok
            have hno : ∀ x, ¬ (val a a' n s < n ∧ val b b' n t < n ∧ x < n) := by
              intro x hh; rcases hok.2.2 with h4 | h4
              · have := val_new (a := a) (a' := a') (n := n) h4; omega
              · have := val_new (a := b) (a' := b') (n := n) h4; omega
            have := hZ (val a a' n s) (val b b' n t) (by have := hno 0; have := G.ma; unfold spZ; omega)
            rw [sum_sym cc _ (fun x _ hne => by have := (hnew _ _ _ (hno x) hne).2.2.1; omega)] at this
            rw [← this]; apply sumN_congr; intro v hv
            simp only [List.set_cons_zero, List.set_cons_succ, ap, hs']; rw [ite_eq_left ⟨hok.1, hok.2.1, hv, by omega⟩])
      SO _ R (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                 rcases hp with rfl | rfl
                 · show hs' 2 2 4 = 0; simp only [hs']; rw [ite_eq_left (by decide)]; exact h1
                 · show hs' 3 3 5 = 0; simp only [hs']; rw [ite_eq_left (by decide)]; exact h2) hR
    have hnz : ∀ x y z, ¬ (x < n ∧ y < n ∧ z < n) → h x y z = 0 := by
      intro x y z hn
      apply Classical.byContradiction; intro hne
      obtain ⟨c1, c2, c3, hm⟩ := hnew x y z hn hne
      have h0 := key _ (List.contains_iff_mem.1 ((List.all_eq_true.1 hcov) _ hm))
      simp only [ap, hs'] at h0
      rw [ite_eq_left ⟨c1, c2, c3, by
        by_cases hx : x < n
        · by_cases hy : y < n
          · exact .inr (.inr (code_new cc (by omega)))
          · exact .inr (.inl (code_new cb (by omega)))
        · exact .inl (code_new ca (by omega))⟩,
        val_code (by omega), val_code (by omega), val_code (by omega)] at h0
      exact hne h0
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

end step

theorem family : ∀ k, ∃ g1 g2 a b c a' b' c', Good (2*(k+2)+1) (k+2) g1 g2 a b c a' b' c' := by
  intro k
  induction k with
  | zero => exact ⟨_, _, _, _, _, _, _, _, base_good⟩
  | succ k ih =>
    obtain ⟨g1, g2, a, b, c, a', b', c', G⟩ := ih
    exact ⟨_, _, _, _, _, _, _, _, step_good G⟩

end HexMin

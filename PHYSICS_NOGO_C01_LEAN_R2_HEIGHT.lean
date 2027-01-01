module
/-
PHYSICS-NOGO-C01-LEAN-001 R2 — the height function on `Γ = SO₃(ℤ[1/6])`.

The height of `g ∈ Γ` is the least `k` such that `3^k g` is an integral matrix.
Main results:
* `exists_intAt`   : `SO₃(ℤ[1/6]) = SO₃(ℤ[1/3])`, so the height exists;
* `height_claim`   : if `g` has height `k+1`, then exactly one of the four products `g R_ℓ`
                     (`ℓ` a body diagonal) has height `k`, and the other three have height `k+2`;
* `height_zero_claim` : if `g` has height `0`, all four products have height `1`.
All statements are proved for every element of the infinite group `Γ`.  Finite case checks
occur only for residues modulo 3, 4 and 9.
-/
public import PHYSICS_NOGO_C01_LEAN_R1_TREE
@[expose] public section


open Matrix

namespace KSProbe

/-! ## Residue computations -/

/-- The body diagonals as integer vectors. -/
def diagZ : Fin 4 → Fin 3 → ℤ := ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1]]

theorem diag_eq_cast (d : Fin 4) (i : Fin 3) : diag d i = (diagZ d i : ℚ) := by
  fin_cases d <;> fin_cases i <;> simp [diag, diagZ]

theorem diagZ_unit (d : Fin 4) (i : Fin 3) : diagZ d i = 1 ∨ diagZ d i = -1 := by
  revert d i; decide

/-- `r · ℓ_d`. -/
def dotD (r : Fin 3 → ℤ) (d : Fin 4) : ℤ :=
  r 0 * diagZ d 0 + r 1 * diagZ d 1 + r 2 * diagZ d 2

theorem even_of_four_dvd {a b c : ℤ} (h : (4 : ℤ) ∣ a * a + b * b + c * c) :
    (2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b ∧ (2 : ℤ) ∣ c := by
  have key : ∀ x y w : ZMod 4, x * x + y * y + w * w = 0 → 2 * x = 0 ∧ 2 * y = 0 ∧ 2 * w = 0 := by
    decide
  have h' := key a b c (by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 h
    push_cast at this
    exact this)
  have conv : ∀ t : ℤ, 2 * (t : ZMod 4) = 0 → (2 : ℤ) ∣ t := by
    intro t ht
    have : (4 : ℤ) ∣ 2 * t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 (by push_cast; exact ht)
    omega
  exact ⟨conv a h'.1, conv b h'.2.1, conv c h'.2.2⟩

/-- If `4^m` divides `a² + b² + c²`, then `2^m` divides `a`, `b` and `c`. -/
theorem two_pow_dvd : ∀ (m : ℕ) (a b c : ℤ), (4 : ℤ) ^ m ∣ a * a + b * b + c * c →
    (2 : ℤ) ^ m ∣ a ∧ (2 : ℤ) ^ m ∣ b ∧ (2 : ℤ) ^ m ∣ c
  | 0, _, _, _, _ => by simp
  | m + 1, a, b, c, h => by
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩ :=
      even_of_four_dvd ((Dvd.intro_left (4 ^ m) (pow_succ (4 : ℤ) m).symm).trans h)
    have h' : (4 : ℤ) ^ m ∣ a' * a' + b' * b' + c' * c' := by
      have : (4 : ℤ) * 4 ^ m ∣ 4 * (a' * a' + b' * b' + c' * c') := by
        convert h using 1 <;> ring
      exact (mul_dvd_mul_iff_left (by norm_num)).1 this
    obtain ⟨h1, h2, h3⟩ := two_pow_dvd m a' b' c' h'
    rw [pow_succ']
    exact ⟨mul_dvd_mul_left 2 h1, mul_dvd_mul_left 2 h2, mul_dvd_mul_left 2 h3⟩

/-- `3` divides every coordinate. -/
def Div3 (r : Fin 3 → ℤ) : Prop := ∀ j, (3 : ℤ) ∣ r j

theorem cast3 (t : ℤ) : (3 : ℤ) ∣ t ↔ (t : ZMod 3) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd t 3).symm

theorem cast9 (t : ℤ) : (9 : ℤ) ∣ t ↔ (t : ZMod 9) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd t 9).symm

/-- An isotropic vector modulo 3 is zero or has no zero coordinate. -/
theorem isotropic_all {a b c : ℤ} (h : (3 : ℤ) ∣ a * a + b * b + c * c) :
    ((3 : ℤ) ∣ a ↔ (3 : ℤ) ∣ b) ∧ ((3 : ℤ) ∣ a ↔ (3 : ℤ) ∣ c) := by
  have key : ∀ x y w : ZMod 3, x * x + y * y + w * w = 0 →
      ((x = 0 ↔ y = 0) ∧ (x = 0 ↔ w = 0)) := by decide
  rw [cast3] at h
  push_cast at h
  simpa only [cast3] using key a b c h

/-- A nonzero isotropic vector modulo 3 is orthogonal to exactly one body diagonal. -/
theorem existsUnique_diag {r : Fin 3 → ℤ} (h : (3 : ℤ) ∣ r 0 * r 0 + r 1 * r 1 + r 2 * r 2)
    (hr : ¬ Div3 r) : ∃! d, (3 : ℤ) ∣ dotD r d := by
  have key : ∀ x y w : ZMod 3, x * x + y * y + w * w = 0 → ¬ (x = 0 ∧ y = 0 ∧ w = 0) →
      ∃ d : Fin 4, (x * (diagZ d 0 : ZMod 3) + y * (diagZ d 1 : ZMod 3) +
        w * (diagZ d 2 : ZMod 3) = 0) ∧
        ∀ d' : Fin 4, (x * (diagZ d' 0 : ZMod 3) + y * (diagZ d' 1 : ZMod 3) +
        w * (diagZ d' 2 : ZMod 3) = 0) → d' = d := by decide
  rw [cast3] at h
  push_cast at h
  obtain ⟨d, h1, h2⟩ := key _ _ _ h (fun ⟨h0, h1, h2⟩ => hr fun j => by
    rw [cast3]; fin_cases j
    exacts [h0, h1, h2])
  have conv : ∀ d, (3 : ℤ) ∣ dotD r d ↔ (r 0 * (diagZ d 0 : ZMod 3) + r 1 * (diagZ d 1 : ZMod 3) +
      r 2 * (diagZ d 2 : ZMod 3) = 0) := by
    intro d; rw [cast3, dotD]; push_cast; rfl
  exact ⟨d, (conv d).2 h1, fun d' h' => h2 d' ((conv d').1 h')⟩

/-- Two orthogonal nonzero isotropic vectors modulo 3 select the same body diagonal. -/
theorem same_diag {r s : Fin 3 → ℤ} (hr2 : (3 : ℤ) ∣ r 0 * r 0 + r 1 * r 1 + r 2 * r 2)
    (hs2 : (3 : ℤ) ∣ s 0 * s 0 + s 1 * s 1 + s 2 * s 2)
    (hrs : (3 : ℤ) ∣ r 0 * s 0 + r 1 * s 1 + r 2 * s 2) (hr : ¬ Div3 r)
    {d : Fin 4} (hd : (3 : ℤ) ∣ dotD r d) : (3 : ℤ) ∣ dotD s d := by
  have key : ∀ x y w : ZMod 3, x * x + y * y + w * w = 0 → ¬ (x = 0 ∧ y = 0 ∧ w = 0) →
      ∀ x' y' w' : ZMod 3, x' * x' + y' * y' + w' * w' = 0 → x * x' + y * y' + w * w' = 0 →
      ∀ d : Fin 4, (x * (diagZ d 0 : ZMod 3) + y * (diagZ d 1 : ZMod 3) +
        w * (diagZ d 2 : ZMod 3) = 0) → (x' * (diagZ d 0 : ZMod 3) + y' * (diagZ d 1 : ZMod 3) +
        w' * (diagZ d 2 : ZMod 3) = 0) := by decide +kernel
  rw [cast3] at *
  rw [dotD] at *
  push_cast at *
  refine key _ _ _ hr2 (fun ⟨h0, h1, h2⟩ => hr fun j => ?_) _ _ _ hs2 hrs d hd
  rw [cast3]; fin_cases j
  exacts [h0, h1, h2]

/-- The descent congruence.  It uses that the norm is divisible by `9`, not only by `3`. -/
theorem descent_mod9 {r : Fin 3 → ℤ} (h : (9 : ℤ) ∣ r 0 * r 0 + r 1 * r 1 + r 2 * r 2)
    (hr : ¬ Div3 r) {d : Fin 4} (hd : (3 : ℤ) ∣ dotD r d) (j : Fin 3) :
    (9 : ℤ) ∣ 2 * dotD r d * diagZ d j - 3 * r j := by
  have key : ∀ x y w : ZMod 9, x * x + y * y + w * w = 0 →
      ¬ (3 * x = 0 ∧ 3 * y = 0 ∧ 3 * w = 0) → ∀ d : Fin 4,
      3 * (x * (diagZ d 0 : ZMod 9) + y * (diagZ d 1 : ZMod 9) + w * (diagZ d 2 : ZMod 9)) = 0 →
      ∀ j : Fin 3, 2 * (x * (diagZ d 0 : ZMod 9) + y * (diagZ d 1 : ZMod 9) +
        w * (diagZ d 2 : ZMod 9)) * (diagZ d j : ZMod 9) - 3 * (![x, y, w] j) = 0 := by
    decide +kernel
  have c3 : ∀ t : ℤ, 3 * (t : ZMod 9) = 0 ↔ (3 : ℤ) ∣ t := by
    intro t
    have : 3 * (t : ZMod 9) = ((3 * t : ℤ) : ZMod 9) := by push_cast; rfl
    rw [this, ← cast9]
    omega
  rw [cast9] at h ⊢
  push_cast at h
  have h2 := key _ _ _ h (fun ⟨h0, h1, h2⟩ => hr fun j => by
    fin_cases j
    exacts [(c3 _).1 h0, (c3 _).1 h1, (c3 _).1 h2]) d (by
      have := (c3 _).2 hd
      rw [dotD] at this
      push_cast at this
      exact this) j
  rw [dotD]
  push_cast
  convert h2 using 3
  fin_cases j <;> rfl

/-! ## Denominators -/

/-- `3^k g` is integral. -/
def IntAt (k : ℕ) (g : SO3) : Prop := ∀ i j, ∃ m : ℤ, g.1 i j * 3 ^ k = m

theorem IntAt.mono {k l : ℕ} (h : k ≤ l) {g : SO3} (hg : IntAt k g) : IntAt l g := by
  intro i j
  obtain ⟨m, hm⟩ := hg i j
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨m * 3 ^ t, by push_cast; rw [← hm, pow_add]; ring⟩

theorem intAt_zero_iff (g : SO3) : IntAt 0 g ↔ g ∈ Octa := by
  refine forall_congr' fun i => forall_congr' fun j => ?_
  simp only [pow_zero, mul_one, RingHom.mem_range, eq_intCast]
  exact exists_congr fun _ => eq_comm

theorem IntAt.mul_Octa {k : ℕ} {g h : SO3} (hg : IntAt k g) (hh : h ∈ Octa) :
    IntAt k (g * h) := by
  choose m hm using hg
  choose n hn using hh
  intro i j
  refine ⟨m i 0 * n 0 j + m i 1 * n 1 j + m i 2 * n 2 j, ?_⟩
  change (g.1 * h.1) i j * 3 ^ k = _
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  push_cast
  simp only [eq_intCast] at hn
  rw [← hm, ← hm, ← hm, hn, hn, hn]
  ring

/-- Lemma 3.3 of the manuscript, `SO₃(ℤ[1/6]) = SO₃(ℤ[1/3])`: some `3^k g` is integral. -/
theorem exists_intAt {g : SO3} (hg : g ∈ Gam) : ∃ k, IntAt k g := by
  have hrow : ∀ i, ∃ k, ∀ j, ∃ m : ℤ, g.1 i j * 3 ^ k = m := by
    intro i
    obtain ⟨n0, u0, h0⟩ := hg i 0
    obtain ⟨n1, u1, h1⟩ := hg i 1
    obtain ⟨n2, u2, h2⟩ := hg i 2
    let n := n0 + n1 + n2
    have e0 : g.1 i 0 * 6 ^ n = ((u0 * 6 ^ (n1 + n2) : ℤ) : ℚ) := by
      push_cast; rw [← h0]; simp only [n, pow_add]; ring
    have e1 : g.1 i 1 * 6 ^ n = ((u1 * 6 ^ (n0 + n2) : ℤ) : ℚ) := by
      push_cast; rw [← h1]; simp only [n, pow_add]; ring
    have e2 : g.1 i 2 * 6 ^ n = ((u2 * 6 ^ (n0 + n1) : ℤ) : ℚ) := by
      push_cast; rw [← h2]; simp only [n, pow_add]; ring
    generalize u0 * 6 ^ (n1 + n2) = a at e0
    generalize u1 * 6 ^ (n0 + n2) = b at e1
    generalize u2 * 6 ^ (n0 + n1) = c at e2
    have hn : g.1 i 0 * g.1 i 0 + g.1 i 1 * g.1 i 1 + g.1 i 2 * g.1 i 2 = 1 := by
      have := congrFun (congrFun (SO3.mul_transpose g) i) i
      simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
    have hs : a * a + b * b + c * c = 4 ^ n * 9 ^ n := by
      have : ((a * a + b * b + c * c : ℤ) : ℚ) = ((4 ^ n * 9 ^ n : ℤ) : ℚ) := by
        push_cast
        rw [← e0, ← e1, ← e2, ← mul_pow]
        have h36 : (4 * 9 : ℚ) ^ n = 6 ^ n * 6 ^ n := by rw [← mul_pow]; norm_num
        rw [h36]
        linear_combination (6 ^ n * 6 ^ n) * hn
      exact_mod_cast this
    obtain ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩⟩ := two_pow_dvd n a b c ⟨9 ^ n, hs⟩
    have h2 : (2 : ℚ) ^ n ≠ 0 := by positivity
    have h6 : (6 : ℚ) ^ n = 2 ^ n * 3 ^ n := by rw [← mul_pow]; norm_num
    have fin : ∀ (x : ℚ) (a a' : ℤ), x * 6 ^ n = a → a = 2 ^ n * a' → x * 3 ^ n = a' := by
      intro x a a' h h'
      rw [h', h6] at h
      push_cast at h
      apply mul_left_cancel₀ h2
      linear_combination h
    refine ⟨n, fun j => ?_⟩
    fin_cases j
    exacts [⟨a', fin _ _ _ e0 ha⟩, ⟨b', fin _ _ _ e1 hb⟩, ⟨c', fin _ _ _ e2 hc⟩]
  choose k hk using hrow
  refine ⟨k 0 + k 1 + k 2, fun i j => ?_⟩
  obtain ⟨m, hm⟩ := hk i j
  have hle : k i ≤ k 0 + k 1 + k 2 := by fin_cases i <;> simp <;> omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
  exact ⟨m * 3 ^ t, by rw [ht]; push_cast; rw [← hm, pow_add]; ring⟩

/-! ## Multiplication by the rotations about the body diagonals -/

theorem diag_ne : ∀ d, diag d ≠ 0 := by decide +kernel

/-- `R_ℓ` for the body diagonal `ℓ = diag d`. -/
def Rd (d : Fin 4) : SO3 := rot (diag d) (diag_ne d)

theorem Rd_zero : Rd 0 = z := rfl

theorem Rd_sq (d : Fin 4) : Rd d * Rd d = 1 := (rot_isInvol _).2

theorem Rd_not_mem_Octa (d : Fin 4) : Rd d ∉ Octa := by
  rw [mem_Octa_iff]
  have h : ∀ d, rotM (diag d) ∉ OList := by decide +kernel
  exact h d

theorem mul_Rd_apply (g : SO3) (d : Fin 4) (i j : Fin 3) :
    3 * (g * Rd d).1 i j = 2 * (g.1 i 0 * diagZ d 0 + g.1 i 1 * diagZ d 1 + g.1 i 2 * diagZ d 2) *
      diagZ d j - 3 * g.1 i j := by
  have hR : ∀ d i j, 3 * rotM (diag d) i j =
      2 * diag d i * diag d j - 3 * (1 : M3) i j := by decide +kernel
  change 3 * (g.1 * rotM (diag d)) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  have h0 := hR d 0 j
  have h1 := hR d 1 j
  have h2 := hR d 2 j
  have hone : g.1 i j = g.1 i 0 * (1 : M3) 0 j + g.1 i 1 * (1 : M3) 1 j
      + g.1 i 2 * (1 : M3) 2 j := by
    have := congrFun (congrFun (Matrix.mul_one g.1) i) j
    rw [Matrix.mul_apply, Fin.sum_univ_three] at this
    exact this.symm
  simp only [diag_eq_cast] at h0 h1 h2
  rw [hone]
  linear_combination g.1 i 0 * h0 + g.1 i 1 * h1 + g.1 i 2 * h2

section Step
variable {g : SO3} {k : ℕ} {N : Fin 3 → Fin 3 → ℤ}

theorem mul_Rd_scaled (hN : ∀ i j, g.1 i j * 3 ^ k = N i j) (d : Fin 4) (i j : Fin 3) :
    3 * ((g * Rd d).1 i j * 3 ^ k) = ((2 * dotD (N i) d * diagZ d j - 3 * N i j : ℤ) : ℚ) := by
  have := mul_Rd_apply g d i j
  rw [dotD]
  push_cast
  rw [← hN, ← hN, ← hN, ← hN]
  linear_combination (3 ^ k) * this

/-- Height grows by at most one. -/
theorem IntAt.mul_Rd (hg : IntAt k g) (d : Fin 4) : IntAt (k + 1) (g * Rd d) := by
  choose N hN using hg
  intro i j
  refine ⟨2 * dotD (N i) d * diagZ d j - 3 * N i j, ?_⟩
  rw [← mul_Rd_scaled hN]; ring

/-- `3^k g R_ℓ` is integral if and only if `3^k g ℓ ≡ 0 (mod 3)`. -/
theorem intAt_mul_Rd_iff (hN : ∀ i j, g.1 i j * 3 ^ k = N i j) (d : Fin 4) :
    IntAt k (g * Rd d) ↔ ∀ i, (3 : ℤ) ∣ dotD (N i) d := by
  constructor
  · intro h i
    obtain ⟨m, hm⟩ := h i 0
    have h1 := mul_Rd_scaled hN d i 0
    rw [hm] at h1
    have h2 : 3 * m = 2 * dotD (N i) d * diagZ d 0 - 3 * N i 0 := by exact_mod_cast h1
    rcases diagZ_unit d 0 with h | h <;> rw [h] at h2 <;> omega
  · intro h i j
    obtain ⟨t, ht⟩ := h i
    refine ⟨2 * t * diagZ d j - N i j, ?_⟩
    have h1 := mul_Rd_scaled hN d i j
    rw [ht] at h1
    push_cast at h1 ⊢
    linear_combination h1 / 3

theorem rows_scaled (hN : ∀ i j, g.1 i j * 3 ^ k = N i j) (i i' : Fin 3) :
    N i 0 * N i' 0 + N i 1 * N i' 1 + N i 2 * N i' 2 = if i = i' then 9 ^ k else 0 := by
  have h := congrFun (congrFun (SO3.mul_transpose g) i) i'
  rw [Matrix.mul_apply, Fin.sum_univ_three] at h
  simp only [Matrix.transpose_apply, Matrix.one_apply] at h
  have h9 : (9 : ℚ) ^ k = 3 ^ k * 3 ^ k := by rw [← mul_pow]; norm_num
  have : ((N i 0 * N i' 0 + N i 1 * N i' 1 + N i 2 * N i' 2 : ℤ) : ℚ) =
      ((if i = i' then 9 ^ k else 0 : ℤ) : ℚ) := by
    push_cast
    rw [← hN, ← hN, ← hN, ← hN, ← hN, ← hN]
    split_ifs at h ⊢
    · rw [h9]; linear_combination (3 ^ k * 3 ^ k) * h
    · linear_combination (3 ^ k * 3 ^ k) * h
  exact_mod_cast this

theorem cols_scaled (hN : ∀ i j, g.1 i j * 3 ^ k = N i j) (j : Fin 3) :
    N 0 j * N 0 j + N 1 j * N 1 j + N 2 j * N 2 j = 9 ^ k := by
  have h := congrFun (congrFun (SO3.transpose_mul g) j) j
  rw [Matrix.mul_apply, Fin.sum_univ_three] at h
  simp only [Matrix.transpose_apply, Matrix.one_apply_eq] at h
  have h9 : (9 : ℚ) ^ k = 3 ^ k * 3 ^ k := by rw [← mul_pow]; norm_num
  have : ((N 0 j * N 0 j + N 1 j * N 1 j + N 2 j * N 2 j : ℤ) : ℚ) = ((9 ^ k : ℤ) : ℚ) := by
    push_cast
    rw [← hN, ← hN, ← hN, h9]
    linear_combination (3 ^ k * 3 ^ k) * h
  exact_mod_cast this

/-- **The descent step.**  If `3^(k+1) g` is integral and `3^k g` is not, then there is a body
diagonal `d` with `3^k g R_d` integral, and `3^(k+1) g R_d'` is not integral for `d' ≠ d`. -/
theorem descent (hg : IntAt (k + 1) g) (hg' : ¬ IntAt k g) :
    ∃ d, IntAt k (g * Rd d) ∧ ∀ d', IntAt (k + 1) (g * Rd d') → d' = d := by
  choose N hN using hg
  have hp : (9 : ℤ) ∣ 9 ^ (k + 1) := dvd_pow_self 9 (Nat.succ_ne_zero k)
  have hp3 : (3 : ℤ) ∣ 9 ^ (k + 1) := (by norm_num : (3 : ℤ) ∣ 9).trans hp
  have hrow : ∀ i, (9 : ℤ) ∣ N i 0 * N i 0 + N i 1 * N i 1 + N i 2 * N i 2 := fun i => by
    rw [rows_scaled hN i i, if_pos rfl]; exact hp
  have hrow3 : ∀ i, (3 : ℤ) ∣ N i 0 * N i 0 + N i 1 * N i 1 + N i 2 * N i 2 := fun i =>
    (by norm_num : (3 : ℤ) ∣ 9).trans (hrow i)
  -- some entry is not divisible by 3
  have hex : ∃ i j, ¬ (3 : ℤ) ∣ N i j := by
    by_contra hcon
    push Not at hcon
    apply hg'
    intro i j
    obtain ⟨m, hm⟩ := hcon i j
    refine ⟨m, ?_⟩
    have := hN i j
    rw [hm, pow_succ] at this
    push_cast at this
    linear_combination this / 3
  -- hence no row vanishes modulo 3
  have hnz : ∀ i, ¬ Div3 (N i) := by
    obtain ⟨i₀, j₀, h⟩ := hex
    have hc := isotropic_all (a := N 0 j₀) (b := N 1 j₀) (c := N 2 j₀)
      (by rw [cols_scaled hN]; exact hp3)
    intro i hi
    have hi := hi j₀
    apply h
    have h0 : (3 : ℤ) ∣ N 0 j₀ := by
      fin_cases i
      exacts [hi, hc.1.2 hi, hc.2.2 hi]
    fin_cases i₀
    exacts [h0, hc.1.1 h0, hc.2.1 h0]
  obtain ⟨d, hd, huniq⟩ := existsUnique_diag (hrow3 0) (hnz 0)
  have hall : ∀ i, (3 : ℤ) ∣ dotD (N i) d := by
    intro i
    refine same_diag (hrow3 0) (hrow3 i) ?_ (hnz 0) hd
    rw [rows_scaled hN 0 i]
    split_ifs
    exacts [hp3, dvd_zero _]
  refine ⟨d, fun i j => ?_, fun d' hd' => huniq d' ((intAt_mul_Rd_iff hN d').1 hd' 0)⟩
  obtain ⟨m, hm⟩ := descent_mod9 (hrow i) (hnz i) (hall i) j
  refine ⟨m, ?_⟩
  have h1 := mul_Rd_scaled hN d i j
  rw [hm, pow_succ] at h1
  push_cast at h1
  linear_combination h1 / 9

end Step

/-! ## The height -/

open Classical in
/-- The least `k` such that `3^k g` is integral. -/
noncomputable def ht (g : Gam) : ℕ := Nat.find (exists_intAt g.2)

theorem ht_le_iff (g : Gam) (k : ℕ) : ht g ≤ k ↔ IntAt k g := by
  classical
  constructor
  · intro h
    exact IntAt.mono h (Nat.find_spec (exists_intAt g.2))
  · exact fun h => Nat.find_min' _ h

theorem ht_eq_zero_iff (g : Gam) : ht g = 0 ↔ (g : SO3) ∈ Octa := by
  rw [← Nat.le_zero, ht_le_iff, intAt_zero_iff]

theorem Rd_mem_Gam (d : Fin 4) : Rd d ∈ Gam := by
  have h : ∀ d i j, (rotM (diag d) i j * 6 ^ 1).den = 1 := by decide +kernel
  intro i j
  refine ⟨1, (rotM (diag d) i j * 6 ^ 1).num, ?_⟩
  change rotM (diag d) i j * 6 ^ 1 = _
  exact ((Rat.den_eq_one_iff _).1 (h d i j)).symm

/-- `R_ℓ` as an element of `Γ`. -/
def RdG (d : Fin 4) : Gam := ⟨Rd d, Rd_mem_Gam d⟩

theorem RdG_sq (d : Fin 4) : RdG d * RdG d = 1 := Subtype.ext (Rd_sq d)

/-- The height depends only on the coset `gO`. -/
theorem ht_mul_Octa (g h : Gam) (hh : (h : SO3) ∈ Octa) : ht (g * h) = ht g := by
  apply le_antisymm
  · rw [ht_le_iff]
    exact IntAt.mul_Octa ((ht_le_iff g _).1 le_rfl) hh
  · rw [ht_le_iff]
    have := IntAt.mul_Octa ((ht_le_iff (g * h) _).1 le_rfl) (Octa.inv_mem hh)
    simpa using this

theorem ht_mul_Rd_le (g : Gam) (d : Fin 4) : ht (g * RdG d) ≤ ht g + 1 := by
  rw [ht_le_iff]
  exact IntAt.mul_Rd ((ht_le_iff g _).1 le_rfl) d

theorem ht_le_mul_Rd (g : Gam) (d : Fin 4) : ht g ≤ ht (g * RdG d) + 1 := by
  have := ht_mul_Rd_le (g * RdG d) d
  rwa [mul_assoc, RdG_sq, mul_one] at this

/-- **The height claim.**  An element of height `k+1` has exactly one neighbor of height `k`,
and its other three neighbors have height `k+2`. -/
theorem height_claim (g : Gam) (k : ℕ) (hk : ht g = k + 1) :
    ∃ d, ht (g * RdG d) = k ∧ ∀ d', d' ≠ d → ht (g * RdG d') = k + 2 := by
  have h1 : IntAt (k + 1) (g : SO3) := (ht_le_iff g _).1 hk.le
  have h2 : ¬ IntAt k (g : SO3) := fun h => by
    have := (ht_le_iff g k).2 h
    omega
  obtain ⟨d, hd, hu⟩ := descent h1 h2
  refine ⟨d, ?_, fun d' hd' => ?_⟩
  · have a := (ht_le_iff (g * RdG d) k).2 hd
    have b := ht_le_mul_Rd g d
    omega
  · have a : ¬ ht (g * RdG d') ≤ k + 1 := fun h =>
      hd' (hu d' ((ht_le_iff (g * RdG d') (k + 1)).1 h))
    have b := ht_mul_Rd_le g d'
    omega

/-- At height `0` all four neighbors have height `1`. -/
theorem height_zero_claim (g : Gam) (hk : ht g = 0) (d : Fin 4) : ht (g * RdG d) = 1 := by
  have a := ht_mul_Rd_le g d
  have b : ht (g * RdG d) ≠ 0 := by
    intro h
    rw [ht_eq_zero_iff] at h hk
    apply Rd_not_mem_Octa d
    have := Octa.mul_mem (Octa.inv_mem hk) h
    simpa [RdG] using this
  omega

/-- Neighbors never have the same height. -/
theorem ht_mul_Rd_ne (g : Gam) (d : Fin 4) : ht (g * RdG d) ≠ ht g := by
  rcases h : ht g with _ | k
  · rw [height_zero_claim g h]; omega
  · obtain ⟨d₀, h1, h2⟩ := height_claim g k h
    by_cases hd : d = d₀
    · rw [hd, h1]; omega
    · rw [h2 d hd]; omega

end KSProbe

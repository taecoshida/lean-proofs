module

public import KroneckerHeight

@[expose] public section

/-!
# Proofs of the two statements in `Challenge.lean`

The definitions repeat those of `Challenge.lean` verbatim. The proofs reduce them to the
development in `KroneckerHeight/`.
-/

namespace KroneckerHeight

/-- Integer matrices with `m` rows and `n` columns. -/
abbrev IntMatrix (m n : Nat) := Fin m → Fin n → Int

/-- The sum `f 0 + f 1 + ⋯ + f (n - 1)`. -/
def finSum {n : Nat} (f : Fin n → Int) : Int := ((List.finRange n).map f).sum

/-- `x` is an integer kernel vector of `A`, that is, `A x = 0`. -/
def InKernel {m n : Nat} (A : IntMatrix m n) (x : Fin n → Int) : Prop :=
  ∀ r, finSum (fun c => A r c * x c) = 0

/-- `A` has a nonzero integer kernel vector all of whose coordinates have absolute value at
most `b`. -/
def HasKernelVectorOfNormAtMost {m n : Nat} (A : IntMatrix m n) (b : Nat) : Prop :=
  ∃ x : Fin n → Int, InKernel A x ∧ (∃ c, x c ≠ 0) ∧ ∀ c, (x c).natAbs ≤ b

/-- `h(A) = h`: the integer kernel of `A` is nontrivial, and `h` is the least maximum norm of a
nonzero integer kernel vector. -/
def HasKernelHeight {m n : Nat} (A : IntMatrix m n) (h : Nat) : Prop :=
  HasKernelVectorOfNormAtMost A h ∧ ∀ b, HasKernelVectorOfNormAtMost A b → h ≤ b

/-- The quotient `⌊c / q⌋` of an index `c < n * q`, as an index below `n`. -/
def blockIndex {n q : Nat} (c : Fin (n * q)) : Fin n :=
  ⟨c.val / q, Nat.div_lt_of_lt_mul (Nat.mul_comm n q ▸ c.isLt)⟩

/-- The remainder `c mod q` of an index `c < n * q`, as an index below `q`. -/
def innerIndex {n q : Nat} (c : Fin (n * q)) : Fin q :=
  ⟨c.val % q, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
    have := c.isLt; simp [h] at this)⟩

/-- The usual Kronecker product `A ⊗ B`. Its entry in row `r` and column `c` is
`A (⌊r / p⌋, ⌊c / q⌋) * B (r mod p, c mod q)`. -/
def kronecker {m n p q : Nat} (A : IntMatrix m n) (B : IntMatrix p q) :
    IntMatrix (m * p) (n * q) :=
  fun r c => A (blockIndex r) (blockIndex c) * B (innerIndex r) (innerIndex c)

/-- Every entry of `A` is `0` or `1`. -/
def IsBinary {m n : Nat} (A : IntMatrix m n) : Prop := ∀ r c, A r c = 0 ∨ A r c = 1

/-- Every row sum of `A` is at most three. For a 0-1 matrix this says that every row contains at
most three ones. -/
def RowSumsAtMostThree {m n : Nat} (A : IntMatrix m n) : Prop := ∀ r, finSum (A r) ≤ 3

/-- The exceptional pairs `H ≤ J`: `J = 2L` is even with `J ≤ 2H`, and either `L` is odd and
`4H ≤ 5L`, or `L` is divisible by three and `H = L`. Here `L = J / 2`. -/
def Exceptional (H J : Nat) : Prop :=
  J % 2 = 0 ∧ J ≤ 2 * H ∧
    ((J / 2 % 2 = 1 ∧ 4 * H ≤ 5 * (J / 2)) ∨ (J / 2 % 3 = 0 ∧ H = J / 2))

instance (H J : Nat) : Decidable (Exceptional H J) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The closed formula for the maximum: `1` if `H = 1`; otherwise `U = min(H, ⌊J / 2⌋)`, lowered
by one exactly for the exceptional pairs. -/
def extremalHeight (H J : Nat) : Nat :=
  if H = 1 then 1
  else if Exceptional H J then min H (J / 2) - 1
  else min H (J / 2)

/-! ## Bridge from the statement layer to the proof development

`SquareHeight` indexes the rows and columns of a product by pairs. The lemmas below pass to the
ordinary Kronecker matrix with indices below `m * p` and `n * q`. -/

private theorem finSum_eq {n : Nat} (f : Fin n → Int) : finSum f = SquareHeight.fs f := rfl

private def natSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, g => g 0 + natSum n (fun i => g (i + 1))

private theorem natSum_congr : ∀ (n : Nat) (f g : Nat → Int), (∀ i, i < n → f i = g i) →
    natSum n f = natSum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [natSum]
    rw [h 0 (by omega), natSum_congr n _ _ fun i hi => h (i + 1) (by omega)]

private theorem finSum_natSum : ∀ (n : Nat) (g : Nat → Int),
    finSum (fun i : Fin n => g i.val) = natSum n g
  | 0, _ => rfl
  | n + 1, g => by
    have ih := finSum_natSum n (fun i => g (i + 1))
    unfold finSum at ih ⊢
    simp only [List.finRange_succ, List.map_cons, List.map_map, List.sum_cons, natSum]
    rw [← ih]
    rfl

private theorem natSum_add : ∀ (a b : Nat) (g : Nat → Int),
    natSum (a + b) g = natSum a g + natSum b (fun i => g (a + i))
  | 0, b, g => by simp [natSum]
  | a + 1, b, g => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [natSum]
    rw [natSum_add a b, Int.add_assoc]
    congr 2
    apply natSum_congr
    intro i _
    congr 1
    omega

private theorem natSum_mul (q : Nat) : ∀ (n : Nat) (g : Nat → Int),
    natSum (n * q) g = natSum n (fun i => natSum q (fun j => g (i * q + j)))
  | 0, g => by simp [natSum]
  | n + 1, g => by
    rw [show (n + 1) * q = q + n * q by rw [Nat.succ_mul]; omega, natSum_add, natSum_mul q n]
    simp only [natSum]
    congr 1
    · apply natSum_congr
      intro j _
      congr 1
      omega
    · apply natSum_congr
      intro i _
      apply natSum_congr
      intro j _
      congr 1
      rw [Nat.succ_mul]
      omega

private def join {n q : Nat} (i : Fin n) (j : Fin q) : Fin (n * q) :=
  ⟨i.val * q + j.val, by
    have h : (i.val + 1) * q ≤ n * q := Nat.mul_le_mul_right q i.isLt
    rw [Nat.succ_mul] at h
    omega⟩

private theorem block_join {n q : Nat} (i : Fin n) (j : Fin q) : blockIndex (join i j) = i := by
  apply Fin.ext
  change (i.val * q + j.val) / q = i.val
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt j.isLt, Nat.zero_add]

private theorem inner_join {n q : Nat} (i : Fin n) (j : Fin q) : innerIndex (join i j) = j := by
  apply Fin.ext
  change (i.val * q + j.val) % q = j.val
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

private theorem join_split {n q : Nat} (c : Fin (n * q)) :
    join (blockIndex c) (innerIndex c) = c := by
  apply Fin.ext
  change c.val / q * q + c.val % q = c.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod _ _

private theorem finSum_join {n q : Nat} (f : Fin (n * q) → Int) :
    finSum f = finSum (fun i : Fin n => finSum (fun j : Fin q => f (join i j))) := by
  let g : Nat → Int := fun c => if h : c < n * q then f ⟨c, h⟩ else 0
  have hg : ∀ c : Fin (n * q), g c.val = f c := fun c => by simp [g]
  have h1 : finSum f = natSum (n * q) g := by
    rw [← finSum_natSum]
    congr 1
    funext c
    exact (hg c).symm
  rw [h1, natSum_mul, ← finSum_natSum]
  congr 1
  funext i
  rw [← finSum_natSum]
  congr 1
  funext j
  exact hg (join i j)

private theorem kernel_iff {m n p q : Nat} (A : IntMatrix m n) (B : IntMatrix p q)
    (x : Fin (n * q) → Int) :
    InKernel (kronecker A B) x ↔
      SquareHeight.Mixed.mixKer A B (fun c => x (join c.1 c.2)) := by
  have key : ∀ r s, finSum (fun c => kronecker A B (join r s) c * x c) =
      SquareHeight.fs (fun i => SquareHeight.fs (fun j =>
        SquareHeight.Mixed.mixKron A B (r, s) (i, j) * x (join i j))) := by
    intro r s
    rw [finSum_join]
    simp only [kronecker, block_join, inner_join, finSum_eq, SquareHeight.Mixed.mixKron]
  constructor
  · rintro h ⟨r, s⟩
    rw [← key]
    exact h (join r s)
  · intro h r
    rw [← join_split r, key]
    exact h (blockIndex r, innerIndex r)

private theorem attains_iff {m n p q : Nat} (A : IntMatrix m n) (B : IntMatrix p q) (b : Nat) :
    HasKernelVectorOfNormAtMost (kronecker A B) b ↔
      SquareHeight.Attains (SquareHeight.Mixed.mixKer A B) b := by
  constructor
  · rintro ⟨x, hx, ⟨c, hc⟩, hb⟩
    refine ⟨fun c => x (join c.1 c.2), (kernel_iff A B x).mp hx,
      ⟨(blockIndex c, innerIndex c), ?_⟩, fun c => hb _⟩
    simpa only [join_split] using hc
  · rintro ⟨X, hX, ⟨c, hc⟩, hb⟩
    refine ⟨fun c => X (blockIndex c, innerIndex c), (kernel_iff A B _).mpr ?_,
      ⟨join c.1 c.2, ?_⟩, fun c => hb _⟩
    · simpa only [block_join, inner_join] using hX
    · simpa only [block_join, inner_join] using hc

private theorem height_iff {m n : Nat} (A : IntMatrix m n) (h : Nat) :
    HasKernelHeight A h ↔ SquareHeight.IsHeight (SquareHeight.ker A) h := Iff.rfl

private theorem product_height_iff {m n p q : Nat} (A : IntMatrix m n) (B : IntMatrix p q)
    (h : Nat) : HasKernelHeight (kronecker A B) h ↔
      SquareHeight.IsHeight (SquareHeight.Mixed.mixKer A B) h := by
  unfold HasKernelHeight SquareHeight.IsHeight
  simp only [attains_iff]

private theorem formula_eq (H J : Nat) :
    SquareHeight.Mixed.RatioTwo.optimalHeight H J = extremalHeight H J := by
  unfold SquareHeight.Mixed.RatioTwo.optimalHeight extremalHeight
    SquareHeight.Mixed.RatioTwo.evenValue SquareHeight.Mixed.RatioTwo.simpleUpper
  by_cases h1 : H = 1
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases hg : J % 2 = 0 ∧ J ≤ 2 * H
    · have hmin : min H (J / 2) = J / 2 := by omega
      rw [ite_eq_left hg, hmin]
      by_cases he : SquareHeight.Mixed.RatioTwo.evenGap H (J / 2)
      · have hE : Exceptional H J := ⟨hg.1, hg.2, he⟩
        rw [ite_eq_left he, ite_eq_left hE]
      · have hE : ¬ Exceptional H J := fun h => he h.2.2
        rw [ite_eq_right he, ite_eq_right hE]
    · have hE : ¬ Exceptional H J := fun h => hg ⟨h.1, h.2.1⟩
      rw [ite_eq_right hg, ite_eq_right hE]

private theorem family_sparse (H : Nat) : RowSumsAtMostThree (SquareHeight.family H) := by
  intro r
  have hp (a b : SquareHeight.Col H) : SquareHeight.fs (SquareHeight.pair a b) = 2 := by
    simpa using (SquareHeight.dot_pair a b (fun _ => 1))
  have ht (a b c : SquareHeight.Col H) : SquareHeight.fs (SquareHeight.triple a b c) = 3 := by
    simpa using (SquareHeight.dot_triple a b c (fun _ => 1))
  rw [finSum_eq]
  change SquareHeight.fs (SquareHeight.family H r) ≤ 3
  unfold SquareHeight.family
  split
  · unfold SquareHeight.firstRow
    rw [hp]
    decide
  · unfold SquareHeight.secondRow
    split
    · rw [ht]
      decide
    · rw [hp]
      decide

/-! ## The two compared statements -/

/-- **Exact extremal height.** Let `1 ≤ H ≤ J`.

First, there are 0-1 matrices `A` of size `2H × (2H + 1)` and `B` of size `2J × (2J + 1)`, with at
most three ones in each row, such that `h(A) = H`, `h(B) = J` and
`h(A ⊗ B) = extremalHeight H J`.

Second, for integer matrices `A`, `B` of arbitrary finite sizes with `h(A) = H` and `h(B) = J`,
the height `h(A ⊗ B)` exists and is at most `extremalHeight H J`. -/
theorem exact_extremal_height (H J : Nat) (hH : 1 ≤ H) (hHJ : H ≤ J) :
    (∃ (A : IntMatrix (2 * H) (2 * H + 1)) (B : IntMatrix (2 * J) (2 * J + 1)),
      IsBinary A ∧ RowSumsAtMostThree A ∧ IsBinary B ∧ RowSumsAtMostThree B ∧
      HasKernelHeight A H ∧ HasKernelHeight B J ∧
      HasKernelHeight (kronecker A B) (extremalHeight H J)) ∧
    ∀ (m n p q : Nat) (A : IntMatrix m n) (B : IntMatrix p q),
      HasKernelHeight A H → HasKernelHeight B J →
      ∃ d, HasKernelHeight (kronecker A B) d ∧ d ≤ extremalHeight H J := by
  obtain ⟨bA, bB, hA, hB, hC, hub⟩ :=
    SquareHeight.Mixed.RatioTwo.exact_universal_maximum H J hH hHJ
  rw [formula_eq] at hC hub
  refine ⟨⟨SquareHeight.family H, SquareHeight.family J, bA, family_sparse H, bB,
    family_sparse J, hA, hB, (product_height_iff _ _ _).mpr hC⟩, ?_⟩
  intro m n p q A B ha hb
  obtain ⟨d, hd, hle⟩ := hub m n p q A B ha hb
  exact ⟨d, (product_height_iff _ _ _).mpr hd, hle⟩

/-- **Heights of Kronecker squares.** Let `H ≥ 2`.

First, a number `K` is the height of `A ⊗ A` for some integer matrix `A` of some finite size with
`h(A) = H` if and only if `1 ≤ K ≤ ⌊H / 2⌋`.

Second, every such `K` occurs for a 0-1 matrix `A` of size `2H × (2H + 1)`. -/
theorem square_height_spectrum (H K : Nat) (hH : 2 ≤ H) :
    ((∃ (m n : Nat) (A : IntMatrix m n),
        HasKernelHeight A H ∧ HasKernelHeight (kronecker A A) K) ↔ 1 ≤ K ∧ K ≤ H / 2) ∧
    (1 ≤ K → K ≤ H / 2 →
      ∃ A : IntMatrix (2 * H) (2 * H + 1),
        IsBinary A ∧ HasKernelHeight A H ∧ HasKernelHeight (kronecker A A) K) := by
  constructor
  · constructor
    · rintro ⟨m, n, A, ha, hk⟩
      rw [product_height_iff, SquareHeight.Mixed.mix_square] at hk
      exact ⟨SquareHeight.height_positive hk, hk.2 _ (SquareHeight.small_witness A ha hH)⟩
    · intro h
      obtain ⟨A, _, ha, hk⟩ := (SquareHeight.Spectrum.spectrum H K hH).mpr h
      exact ⟨_, _, A, ha, (product_height_iff _ _ _).mpr hk⟩
  · intro h1 h2
    obtain ⟨A, hA, ha, hk⟩ := (SquareHeight.Spectrum.spectrum H K hH).mpr ⟨h1, h2⟩
    exact ⟨A, hA, ha, (product_height_iff _ _ _).mpr hk⟩

end KroneckerHeight

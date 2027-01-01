module
public import ProductLaw
@[expose] public section

/-! Successive integrations, centering and the tower identity. -/
open Finset
namespace Ordered
noncomputable section
variable {n : ℕ} {B U : Type} [Fintype B] (p : Fin n → Prob B)

def sweep (f : Obs n B U) : ℕ → Obs n B U
  | 0 => f
  | j+1 => if h : j < n then avg p ⟨j,h⟩ (sweep f j) else sweep f j

def diff (f : Obs n B U) (i : Fin n) := sweep p f i.val - sweep p f (i.val+1)

theorem next (f : Obs n B U) (i : Fin n) :
    sweep p f (i.val+1) = avg p i (sweep p f i.val) := by
  rw [sweep,dite_eq_left i.isLt]

theorem centered (f : Obs n B U) (i : Fin n) : avg p i (diff p f i) = 0 := by
  rw [diff,next,map_sub,fixed _ (hidden p i _),sub_self]

theorem early (f : Obs n B U) (i : Fin n) (j : ℕ) (h : i.val < j) :
    blind i (sweep p f j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : j = i.val
    · rw [he,next]; exact hidden _ _ _
    rw [sweep]
    split
    · exact preserve _ _ (ih (by omega))
    exact ih (by omega)

theorem earlier (f : Obs n B U) {i j : Fin n} (h : i < j) :
    blind i (diff p f j) :=
  (early p f i _ h).sub (early p f i _ (Nat.lt_succ_of_lt h))

theorem sweep_plain {f : Obs n B U} (h : plain f) (r : ℕ) : plain (sweep p f r) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [sweep]
    split
    · exact avg_plain _ _ ih
    exact ih

theorem diff_plain {f : Obs n B U} (h : plain f) (i : Fin n) : plain (diff p f i) :=
  (sweep_plain _ h _).sub (sweep_plain _ h _)

omit [Fintype B] in
theorem constant {g : Obs n B U} (hg : plain g) (h : ∀ i, blind i g) (x y : State n B U) : g x = g y := by
  suffices ∀ s : Finset (Fin n), ∀ z : State n B U, (∀ i ∉ s, z.1 i = y.1 i) → g z = g y from
    this univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z he
    exact hg _ _ (funext fun i => he _ (notMem_empty i))
  | @insert i s hi ih =>
    intro z he
    rw [← h i z (y.1 i)]
    apply ih
    intro j hj
    by_cases hji : j = i
    · subst j; simp [change]
    simp only [change,Function.update_of_ne hji]
    exact he _ (by simp [hji,hj])

variable [Fintype U] (q : Prob U)

theorem tower (f : Obs n B U) (r : ℕ) : E p q (sweep p f r) = E p q f := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [sweep]
    split
    · rw [station,ih]
    exact ih

theorem final_avg {f : Obs n B U} (h : plain f) :
    sweep p f n = fun _ => E p q f := by
  funext x
  have he : sweep p f n = fun _ => sweep p f n x :=
    funext fun y => constant (sweep_plain p h n) (fun i => early _ _ i n i.isLt) y x
  have ht := tower p q f n
  rw [he,const] at ht
  exact ht

def center (f : Obs n B U) := f - fun _ => E p q f

theorem telescope {f : Obs n B U} (h : plain f) : ∑ i, diff p f i = center p q f := by
  unfold diff
  rw [Fin.sum_univ_eq_sum_range (fun i => sweep p f i - sweep p f (i+1)),sum_range_sub',final_avg p q h]
  rfl

theorem factor {a g : Obs n B U} {i : Fin n} (hp : plain g)
    (ha : ∀ j, i ≤ j → blind j a) (hg : ∀ j, j < i → blind j g) :
    E p q (a*g) = E p q a * E p q g := by
  have eq (j : ℕ) : E p q (a*sweep p g j) = E p q (a*g) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [sweep]
      split
      next h =>
        let t : Fin n := ⟨j,h⟩
        by_cases h₁ : i ≤ t
        · exact (extract p q (ha t h₁) _).trans ih
        have hs (r : ℕ) : blind t (sweep p g r) := by
          induction r with
          | zero => exact hg t (lt_of_not_ge h₁)
          | succ r ih' =>
            rw [sweep]
            split
            · exact preserve _ _ ih'
            exact ih'
        rw [fixed p (hs _),ih]
      exact ih
  have he := eq n
  rw [final_avg p q hp] at he
  rw [← he]
  simp only [E_apply,Pi.mul_apply,← mul_assoc,← sum_mul]
end
end Ordered
#print axioms Ordered.telescope
#print axioms Ordered.factor

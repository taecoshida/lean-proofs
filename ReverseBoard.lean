module
public import Response
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
variable {P U W X H : Type} [Fintype P] [DecidableEq P] [Fintype U] [Fintype W]
  [AddCommGroup X] [AddCommGroup H] {d n : ℕ}

structure Plays (D : Board n d P) (C : Matrix W U ℤ) where
  input : U ↪ P
  output : W ↪ P
  a : U → ℤ
  b : W → ℤ
  aa : ∀ i, a i * a i = 1
  bb : ∀ i, b i * b i = 1
  coeff : ∀ i j, D.B (output i) (input j) = b i * C i j * a j

namespace Board
open Complementary
variable [NeZero n] (D : Board n d P)
def ground (n : ℕ) [NeZero n] : Finset (Fin n) := univ.erase ⊥

theorem inside {F : Finset (Fin n)} (h : ⊥ ∉ F) : F ⊆ ground n :=
  fun _ ha => mem_erase.mpr ⟨fun he => h (he ▸ ha),mem_univ _⟩

theorem dual_inv :
    let N : Matrix P P ℤ := .of fun i j =>
      boundary (cell (ground n \ D.r i)) (ground n \ D.c j)
    let T : Matrix P P ℤ := .of fun i j =>
      sign (ground n) (D.c i) * D.B j i * sign (ground n) (D.r j)
    T * N = 1 := by
  intro N T
  let s := fun i => sign (ground n) (D.c i)
  let t := fun i => sign (ground n) (D.r i)
  have e (i j) : N i j = s j * t i * D.M j i :=
    Complementary.transpose (inside (D.main i).1) (inside (D.other j).2)
  have e' (i j) : T i j = s i * D.B j i * t j := rfl
  ext i j
  calc
    _ = s i * s j * (D.M * D.B) j i := by
      simp only [Matrix.mul_apply,e,e',mul_sum]
      apply sum_congr rfl
      intro p _
      have h : t p * t p = 1 := squared _ _
      linear_combination s i * s j * D.M j p * D.B p i * h
    _ = _ := by
      rw [D.right,Matrix.one_apply,Matrix.one_apply]
      by_cases he : i = j
      · subst j; simp [s,squared]
      simp [he,Ne.symm he]

def dual {e : ℕ} (hn : n = d + e + 2) : Board n e P where
  r i := ground n \ D.c i
  c i := ground n \ D.r i
  rows i := by
    have hg : (ground n).card = n-1 := by simp [ground]
    refine ⟨NeZero.pos _,?_,?_⟩
    · rw [card_sdiff_of_subset (inside (D.other i).2),hg,(D.other i).1]; omega
    intro a ha
    exact fun h => (mem_erase.mp (mem_sdiff.mp ha).1).1 (Fin.ext h)
  cols i := by
    have hg : (ground n).card = n-1 := by simp [ground]
    refine ⟨?_,?_⟩
    · rw [card_sdiff_of_subset (inside (D.main i).1),hg,(D.main i).2]; omega
    intro a ha
    exact fun h => (mem_erase.mp (mem_sdiff.mp ha).1).1 (Fin.ext h)
  B := .of fun i j => sign (ground n) (D.c i) * D.B j i * sign (ground n) (D.r j)
  inv := D.dual_inv
end Board

open Board Complementary
def Plays.dual {e : ℕ} [NeZero n] {D : Board n d P} {C : Matrix W U ℤ}
    (A : Plays D C) (hn : n = d + e + 2) : Plays (D.dual hn) Cᵀ where
  input := A.output
  output := A.input
  a i := sign (ground n) (D.r (A.output i)) * A.b i
  b j := sign (ground n) (D.c (A.input j)) * A.a j
  aa i := by rw [mul_mul_mul_comm,squared,A.bb,one_mul]
  bb i := by rw [mul_mul_mul_comm,squared,A.aa,one_mul]
  coeff i j := by
    simp only [Board.dual,Matrix.of_apply,Matrix.transpose_apply,A.coeff]
    ring
end Film
end
#print axioms Film.Plays.dual

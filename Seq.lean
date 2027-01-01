module
public import Base
@[expose] public section

open Interference Finset
namespace N
def alt : ℕ → Bool
| 0 => false
| t+1 => !(alt t)
def inp (j : ℕ) (p : Bool) := pr (alt j) p
theorem sorted (j : ℕ) (p : Bool) : (inp j p).1 < (inp j p).2 := by
  unfold inp; cases alt j <;> cases p <;> decide
def dst (d : Bool) (y x : ℤ) (p : Bool) :=
  if p then 32*x + (if d then y else 0) else 8*y
def val (y x : ℤ) (p : Bool) := if p then x else y
def chooseVal (s d : Bool) (y x : ℤ) (p : Bool) :=
  if s then dst d y x p else val y x p
lemma sumEq (f : ℕ → ℤ) (t : ℕ) : Interference.sum f t = ∑ j ∈ range t, f j := by
  induction t with
  | zero => simp [Interference.sum]
  | succ t h => rw [Interference.sum,h,sum_range_succ]
def slow (a : System) : ℕ → ℤ
| 0 => 1
| t+1 => 8 * slow a t +
    ∑ j ∈ range t, if h : j < t then sg (a.sign t j)
      (if a.out t j then 8*slow a j else slow a j) else 0
termination_by t => t
decreasing_by all_goals omega
def fast (a : System) (b : ℕ → Bool) : ℕ → ℤ
| 0 => 1
| t+1 => 32 * fast a b t + digit b (slow a) t +
    ∑ j ∈ range t, if h : j < t then sg (a.sign t j)
      (if a.out t j then 32*fast a b j + digit b (slow a) j else fast a b j) else 0
termination_by t => t
decreasing_by all_goals omega
theorem runs (a : System) (b : ℕ → Bool) (L : ℕ) : Run a L (slow a) (fast a b) b := by
  constructor
  · rw [slow,fast]; exact ⟨rfl,rfl⟩
  · intro t _
    rw [slow,sumEq]
    congr 1
    exact sum_congr rfl fun i hi => by rw [dif_pos (mem_range.mp hi)]; rfl
  · intro t _
    rw [fast,sumEq]
    congr 1
    exact sum_congr rfl fun i hi => by rw [dif_pos (mem_range.mp hi)]; rfl
def atPort (a : System) (b : ℕ → Bool) (i : ℕ) := val (slow a i) (fast a b i)
def across (a : System) (b : ℕ → Bool) (t j : ℕ) :=
  chooseVal (a.out t j) (b j) (slow a j) (fast a b j)
theorem runEq (a : System) (b : ℕ → Bool) (t : ℕ) (p : Bool) :
    atPort a b (t+1) p =
      dst (b t) (slow a t) (fast a b t) p +
      ∑ j ∈ range t, sg (a.sign t j) (across a b t j p) := by
  have h := runs a b (t+1)
  cases p
  · have e := h.slow t (by omega)
    rw [sumEq] at e
    simpa [atPort,val,dst,Yterm,across,chooseVal] using e
  · have e := h.fast t (by omega)
    rw [sumEq] at e
    simpa [atPort,val,dst,Xterm,across,chooseVal,digit] using e
end N

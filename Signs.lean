module
public import Link
public import Seq
@[expose] public section

open Finset HomotopyTypes Interference
namespace N.Frame
variable {n r L : ℕ} (P : Frame n r L)
lemma next {t} (ht : t < L) : P.wt t (t+1) = 1 ∨ P.wt t (t+1) = -1 :=
  P.access ht ht (P.path.pairs (t+1) (by omega)).1
lemma prev {t} (ht : t < L) : P.wt t t = 1 ∨ P.wt t t = -1 :=
  P.access ht ht.le (P.path.link t (by omega))
def orient : ℕ → ℤ
| 0 => 1
| t+1 => -(P.wt t (t+1)) * (P.wt t t * orient t)
lemma orient_pm {t} (ht : t ≤ L) : P.orient t = 1 ∨ P.orient t = -1 := by
  induction t with
  | zero => exact .inl rfl
  | succ t ih =>
    rw [orient]
    rcases P.next ht with h|h <;> rcases P.prev ht with e|e <;>
      rcases ih (by omega) with f|f <;> simp [h,e,f]
def signOf (v : ℤ) : Option Bool := if v = 0 then none else some (decide (v = 1))
def sys : System where
  sign t j := signOf (P.wt t t * P.orient t * (P.wt t j * P.orient j))
  out t j := decide (alt j ≠ alt (t+1))
lemma signLaw {t j} (ht : t < L) (hj : j < t) (z : ℤ) :
    P.wt t j * (P.orient j * z) =
    P.wt t t * P.orient t * sg (P.sys.sign t j) z := by
  simp only [sys]
  have e : P.wt t t * P.orient t = 1 ∨ P.wt t t * P.orient t = -1 := by
    rcases P.prev ht with a|a <;> rcases P.orient_pm ht.le with b|b <;> simp [a,b]
  rw [← mul_assoc]
  rcases e with a|a <;> rcases P.unit t j with b|b|b <;>
    rcases P.orient_pm (show j ≤ L by omega) with c|c <;> norm_num [a,b,c,signOf,sg]
variable (b : ℕ → Bool)
def v (j : ℕ) (e : Edge) (T : ∀ s d, Table s d) : ℤ :=
  P.orient j * lin ((T (alt j) (b j)).f e) (slow P.sys j) (fast P.sys b j)
variable (T : ∀ s d, Table s d)
lemma input (j : ℕ) (p : Bool) :
    P.v b j (inp j p) T = P.orient j * atPort P.sys b j p := by
  cases p <;> simp [v,inp,Table.input,lin,unitVal,atPort,val]
lemma previous (t : ℕ) (p : Bool) :
    P.v b t (inp (t+1) p) T =
    P.orient t * dst (b t) (slow P.sys t) (fast P.sys b t) p := by
  cases p <;> simp [v,inp,alt,Table.output,lin,portVal,dst] <;> split <;> left <;> ring
lemma earlier (t j : ℕ) (p : Bool) :
    P.v b j (inp (t+1) p) T = P.orient j * across P.sys b t j p := by
  by_cases h : alt (t+1) = alt j
  · rw [show inp (t+1) p = inp j p by simp [inp,h],P.input]
    simp [across,chooseVal,atPort,sys,h]
  · have e : alt (t+1) = !(alt j) := by revert h; cases alt (t+1) <;> cases alt j <;> decide
    have hh : inp (t+1) p = inp (j+1) p := by unfold inp; rw [e]; rfl
    rw [hh,P.previous]
    simp [across,chooseVal,sys,Ne.symm h]
lemma cancel {t} (ht : t < L) (p : Bool) :
    ∑ j ∈ range (t+2), P.wt t j * P.v b j (inp (t+1) p) T = 0 := by
  rw [sum_range_succ,sum_range_succ,P.input,P.previous,runEq]
  have ss : (∑ j ∈ range t, P.wt t j * P.v b j (inp (t+1) p) T) =
      P.wt t t * P.orient t *
      ∑ j ∈ range t, sg (P.sys.sign t j) (across P.sys b t j p) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [P.earlier, P.signLaw ht (mem_range.mp hj)]
  rw [ss,orient]
  rcases P.next ht with h|h <;> rw [h] <;> ring
end N.Frame

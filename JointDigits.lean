module
public import Absent
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Joint
variable {I : Type} [Fintype I] {k : I → ℕ} {h : ℕ}

def cell (b : Bool) (i : D k) : Fin 9 → Face (V k h)
  | 0 => (A i,B i,C i)
  | 1 => (A i,B i,Dt i)
  | 2 => (C i,Dt i,Zt i)
  | 3 => (A i,C i,Zt i)
  | 4 => (A i,Dt i,Zt i)
  | 5 => (A i,B i,Zt i)
  | 6 => (O,A i,if b then C i else Dt i)
  | 7 => (O,B i,if b then Dt i else C i)
  | 8 => (O,B i,Zt i)


def outlet (x : X k) : Fin 4 → Face (V k h)
  | 0 => (A x.1,C x.1,U x)
  | 1 => (A x.1,Dt x.1,U x)
  | 2 => (A x.1,B x.1,U x)
  | 3 => (O,B x.1,U x)
def bridgeFace (i : Br k) : Fin 5 → Face (V k h)
  | 0 => (C (lo i),Dt (lo i),C (hi i))
  | 1 => (C (lo i),Dt (lo i),Dt (hi i))
  | 2 => (C (hi i),Dt (lo i),W (lo i))
  | 3 => (W (lo i),C (lo i),Dt (hi i))
  | 4 => (C (hi i),W (lo i),Dt (hi i))


variable {H : Type} [AddCommGroup H] (f : Potential (V k h) H O)
def value (i : D k) := f.val (C i) (Dt i)

omit [Fintype I] in
theorem cell_zero {i : D k} {b : Bool} (hg : ∀ j, eval f (cell b i j) = 0)
    (hz : value f i = 0) (j : Fin 10) : f.val (de i j).1 (de i j).2 = 0 := by
  have e₀ := sub_eq_zero.mp (hg 0)
  have e₁ := sub_eq_zero.mp (hg 1)
  have e₂ := sub_eq_zero.mp (hg 2)
  have e₃ := sub_eq_zero.mp (hg 3)
  have e₄ := sub_eq_zero.mp (hg 4)
  have e₅ := sub_eq_zero.mp (hg 5)
  have e₆ := hg 6
  have e₇ := hg 7
  have e₈ := hg 8
  change f.val (C i) (Dt i) = 0 at hz
  simp only [cell,eval,hz,f.ground,zero_add,sub_zero] at e₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈
  rw [e₈,add_zero] at e₅
  have eq : f.val (A i) (C i) = f.val (A i) (Dt i) := by
    rw [e₂] at e₄
    exact add_right_cancel (e₃.trans e₄.symm)
  have ac : f.val (A i) (C i) = 0 := by
    cases b
    · exact eq.trans e₆
    exact e₆
  have ad := eq.symm.trans ac
  have ab : f.val (A i) (B i) = 0 := by
    cases b
    · change f.val (B i) (C i) = 0 at e₇
      simpa [e₇] using e₀.trans ac
    change f.val (B i) (Dt i) = 0 at e₇
    simpa [e₇] using e₁.trans ad
  have az := e₅.symm.trans ab
  rw [ab,ac,zero_add] at e₀
  rw [ab,ad,zero_add] at e₁
  rw [ac,az,zero_add] at e₃
  rw [ad,az,zero_add] at e₄
  fin_cases j <;> simp [de,ab,ac,ad,e₀,e₁,az,e₈,hz,e₃,e₄]


theorem double_val (hs : (board k h).sparse f) (i : Br k)
    (hg : ∀ j, eval f (bridgeFace i j) = 0) :
    value f (hi i) = value f (lo i) + value f (lo i) ∧
    (value f (lo i) = 0 → ∀ j, f.val (be i j).1 (be i j).2 = 0) := by
  have cc : f.val (C (lo i)) (C (hi i)) = 0 := zero f hs (fun h => h)
  have dd : f.val (Dt (lo i)) (Dt (hi i)) = 0 := zero f hs (fun h => h)
  obtain ⟨cw,dw,_⟩ := free f hs (lo i)
  have e₀ := sub_eq_zero.mp (hg 0)
  have e₁ := sub_eq_zero.mp (hg 1)
  have e₂ := sub_eq_zero.mp (hg 2)
  have e₃ := sub_eq_zero.mp (hg 3)
  have e₄ := sub_eq_zero.mp (hg 4)
  simp only [bridgeFace,cc,dd,dw,add_zero] at e₀ e₁ e₂ e₃ e₄
  rw [f.flip (Dt (lo i)) (C (hi i)),← sub_eq_add_neg,sub_eq_zero] at e₀
  rw [f.flip (W (lo i)) (C (lo i)),cw,neg_zero,zero_add] at e₃
  rw [← e₀] at e₂
  rw [← e₁] at e₃
  constructor
  · unfold value
    rw [← e₄,← e₂,← e₃]
  intro hx j
  unfold value at hx
  have e₅ : f.val (Dt (hi i)) (W (lo i)) = 0 := by rw [f.flip,← e₃,hx,neg_zero]
  fin_cases j <;> simp [be,← e₀,← e₁,← e₂,e₅,hx]



omit [Fintype I] in
theorem numeric_cell (g : Potential (V k h) ℤ O) (i : D k) (b : Bool)
    (hg : ∀ j : Fin 9, j ≠ 5 → j ≠ 8 → eval g (cell b i j) = 0) :
    g.val (C i) (Zt i) = (if b then value g i else 0) +
      eval g (cell b i 8) - eval g (cell b i 5) := by
  have e₀ := hg 0 (by decide) (by decide)
  have e₁ := hg 1 (by decide) (by decide)
  have e₂ := hg 2 (by decide) (by decide)
  have e₃ := hg 3 (by decide) (by decide)
  have e₄ := hg 4 (by decide) (by decide)
  have e₆ := hg 6 (by decide) (by decide)
  have e₇ := hg 7 (by decide) (by decide)
  cases b <;> simp [cell,eval,value,g.ground] at * <;> omega



theorem outlet_zero (x : X k) (hg : ∀ j, eval f (outlet x j) = 0)
    (hz : ∀ j, f.val (de x.1 j).1 (de x.1 j).2 = 0)
    (j : Fin 4) : f.val (xe x j).1 (xe x j).2 = 0 := by
  have a := hg 0
  have b := hg 1
  have c := hg 2
  have e := hg 3
  have ab := hz 0
  have ac := hz 1
  have ad := hz 2
  simp only [de] at ab ac ad
  simp only [outlet,eval,f.ground,zero_add,sub_zero,ac,ad,ab] at a b c e
  rw [e,zero_sub,neg_eq_zero] at c
  rw [c,sub_zero] at a b
  fin_cases j <;> simp [xe,a,b,c,e]

theorem numeric_out (g : Potential (V k h) ℤ O) (x : X k)
    (ha : eval g (outlet x 0) = 0) :
    g.val (C x.1) (U x) = g.val (A x.1) (B x.1) - g.val (A x.1) (C x.1) +
      eval g (outlet x 3) - eval g (outlet x 2) := by
  simp [outlet,eval,g.ground] at *
  omega
end OB.Rim.Joint
end
#print axioms OB.Rim.Joint.double_val
#print axioms OB.Rim.Joint.numeric_out

module
public import MissingChords
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Short
open OB.Sites
variable {k h m : ℕ} (hk : 4 ≤ k+1)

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

def twice (i : Fin k) : Fin 5 → Face (V k h)
  | 0 => (C i.castSucc,Dt i.castSucc,C i.succ)
  | 1 => (C i.castSucc,Dt i.castSucc,Dt i.succ)
  | 2 => (C i.succ,Dt i.castSucc,W hk i)
  | 3 => (W hk i,C i.castSucc,Dt i.succ)
  | 4 => (C i.succ,W hk i,Dt i.succ)

def forms (x : D k → Bool) (cut : Bool) : F k h → Face (V k h)
  | .inl (i,j) => cell (x i) i j
  | .inr (.inl (i,j)) => twice hk i j
  | .inr (.inr (.inl (i,false))) => (Q,C i,Zt i)
  | .inr (.inr (.inl (i,true))) => (Q,Zt i,far hk i)
  | .inr (.inr (.inr (.inl i))) => (Q,far hk i.castSucc,C i.succ)
  | .inr (.inr (.inr (.inr (.inl i)))) => (Q,endpt i.succ,endpt i.castSucc)
  | .inr (.inr (.inr (.inr (.inr false)))) => (O,Q,C 0)
  | .inr (.inr (.inr (.inr (.inr true)))) =>
    if cut then (O,C 0,Dt 0) else (Q,far hk (Fin.last k),endpt (Fin.last h))

def bits (m : ℕ) (i : D k) := m.testBit i.val

theorem unchanged (x : D k → Bool) (u : F k h) (hu : u ≠ lock) :
    forms hk x false u = forms hk x true u := by
  rcases u with ⟨i,j⟩|⟨i,j⟩|⟨i,r⟩|i|i|r
  · rfl
  · rfl
  · cases r <;> rfl
  · rfl
  · rfl
  cases r
  · rfl
  exact (hu rfl).elim

variable {H : Type} [AddCommGroup H] (f : Potential (V k h) H O)
def value (i : D k) := f.val (C i) (Dt i)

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

theorem doubling (hs : (net hk).sparse f) (i : Fin k)
    (hg : ∀ j, eval f (twice hk i j) = 0) :
    value f i.succ = value f i.castSucc + value f i.castSucc ∧
    (value f i.castSucc = 0 → ∀ j, f.val (be hk i j).1 (be hk i j).2 = 0) := by
  obtain ⟨cc,dd,cw,dw⟩ := empty_bridge hk f hs i
  have e₀ := sub_eq_zero.mp (hg 0)
  have e₁ := sub_eq_zero.mp (hg 1)
  have e₂ := sub_eq_zero.mp (hg 2)
  have e₃ := sub_eq_zero.mp (hg 3)
  have e₄ := sub_eq_zero.mp (hg 4)
  simp only [twice,cc,dd,dw,add_zero] at e₀ e₁ e₂ e₃ e₄
  rw [f.flip (Dt i.castSucc) (C i.succ),← sub_eq_add_neg,sub_eq_zero] at e₀
  rw [f.flip (W hk i) (C i.castSucc),cw,neg_zero,zero_add] at e₃
  rw [← e₀] at e₂
  rw [← e₁] at e₃
  constructor
  · unfold value
    rw [← e₄,← e₂,← e₃]
  intro hx j
  unfold value at hx
  have e₅ : f.val (Dt i.succ) (W hk i) = 0 := by rw [f.flip,← e₃,hx,neg_zero]
  fin_cases j <;> simp [be,← e₀,← e₁,← e₂,e₅,hx]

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

end OB.Rim.Short
end
#print axioms OB.Rim.Short.doubling
#print axioms OB.Rim.Short.cell_zero

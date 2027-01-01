module
public import FreshTrace
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Long
open OB.Rim.Short
variable {k h m : ℕ}
variable (f : Potential (Nodes k h) ℤ O)
theorem eval_long (hk : 2 ≤ k+1) (hm : m < 2^(k+1)) (hs : (board k h).sparse f)
    (w : Rows k h → ℤ) (hw : permitted w)
    (he : ∀ i, eval f (faces (bits m) true i) = w i) :
    eval f (faces (bits m) false lock) = (m:ℤ) * w lock + errors w := by
  have value_eq (i : D k) : value f i = 2^i.val * w lock := by
    induction i using Fin.induction with
    | zero =>
      have hh : value f 0 = w lock := (eval_root f _ _).symm.trans (he lock)
      simp [hh]
    | succ i ih =>
      have hg (j) : eval f (bridgeFace i j) = 0 :=
        (he (bridge i j)).trans (hw.1 _ _)
      rw [(double_val f hs i hg).1,ih,Fin.val_succ,Fin.val_castSucc,pow_succ]
      ring
  have cell_eq (i : D k) : f.val (C i) (Zt i) =
      (if m.testBit i.val then (2:ℤ)^i.val * w lock else 0) +
      w (digit i 8) - w (digit i 5) := by
    have hb (j) : eval f (cell (bits m i) i j) = w (digit i j) := he (digit i j)
    rw [numeric_cell f i (bits m i) (fun j h₁ h₂ => (hb j).trans (hw.2 i j h₁ h₂)),
      value_eq,hb,hb]
    rfl
  have H := trace_sum (bits m) f hk hs
  rw [show (fun i => eval f (faces (bits m) true i)) = w from funext he] at H
  simp only [cell_eq,sum_sub_distrib,sum_add_distrib] at H
  rw [expansion m hm] at H
  unfold errors
  omega

theorem include_all (x : D k → Bool) (v : Nodes k h) :
    ∃ t : Rows k h, v ∈ vertices (faces x false t) ∧ witness t := by
  rcases v with (o|p)|⟨i,r⟩
  · cases o
    · exact ⟨digit 0 8,mem_insert_self _ _,private_root _⟩
    exact ⟨read 0,mem_insert_self _ _,public_c _⟩
  · rcases p with i|i|i|i
    · exact ⟨read i,mem_insert_of_mem (mem_insert_self _ _),public_c _⟩
    · exact ⟨move i,mem_insert_of_mem (mem_insert_self _ _),public_d _⟩
    · obtain ⟨j,rfl⟩ := (finRotate (k+1)).surjective i
      exact ⟨move j,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),public_d _⟩
    cases i using Fin.addCases with
    | left j =>
      refine ⟨extra (Fin.castAdd h j),?_,padding _⟩
      simp [vertices,extra,faces,aux,Short.pad]
    | right j =>
      refine ⟨extra (Fin.natAdd (k+1) j),?_,padding _⟩
      simp [vertices,extra,faces,lastV,tailV,Short.pad]
  cases r
  · exact ⟨digit i 5,mem_insert_self _ _,private_ab _⟩
  exact ⟨digit i 5,mem_insert_of_mem (mem_insert_self _ _),private_ab _⟩

theorem verify (hk : 2 ≤ k+1) (hm : m < 2^(k+1)) :
    (board k h).Checked (faces (bits m) false) (faces (bits m) true) lock m where
  same := same _
  vanish H _ g hs he := unique _ g hk hs he
  amount g hs he := by
    rw [eval_long g hk hm hs _ main_row.1 he,main_row.2]
    simp [unit]
  cover v := by
    obtain ⟨t,hv,hn,hp,hs⟩ := include_all (bits m) v
    refine ⟨t,hv,Or.inr ⟨hn,fun g hg he => ?_⟩⟩
    rw [eval_long g hk hm hg _ hp he,show unit t lock = 0 from ite_eq_right hn,mul_zero,zero_add]
    exact hs

abbrev Idx (k h : ℕ) := (board k h).Index (Rows k h)
def rows (k h m : ℕ) := (board k h).fill (faces (bits m) false)


def diagram (hk : 2 ≤ k+1) (h : ℕ) (hm : m < 2^(k+1)) : Seal (rows k h m) m :=
  Edges.certify (board k h) (faces (bits m) false) (faces (bits m) true) lock m
    (verify hk hm) (Fintype.equivOfCardEq Short.size)

def actual (hk : 2 ≤ k+1) (h : ℕ) (hp : 0 < m) (hm : m < 2^(k+1)) : Complex (Nodes k h) (Idx k h) :=
  realizeRaw _ ((diagram hk h hm).independent hp)

def sliced (hk : 2 ≤ k+1) (h : ℕ) (hp : 0 < m) (hm : m < 2^(k+1)) :
    Cut (actual hk h hp hm) (fun _ : Unit => m) := (diagram hk h hm).close hp

end OB.Rim.Long
end
#print axioms OB.Rim.Long.verify
#print axioms OB.Rim.Long.sliced

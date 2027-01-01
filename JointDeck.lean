module
public import JointSymmetry
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Joint
variable {I : Type} [Fintype I] [DecidableEq I] {k : I → ℕ} {h : ℕ}

open OB.Switch
open scoped OB.Rim.Short
variable {d b : I → ℕ}

theorem count (pos : ∀ i, 0 < d i) (lim : ∀ i, d i < 2^(k i + 1)) (S : Finset (V k h)) :
    (tree h pos lim).num S =
    ∑ t : Index k h, present S (arrangement (k:=k) d t) := by
  rw [Short.num_eq]
  rfl

theorem all_counts (x y : D k → Bool) (S : Finset (V k h)) :
    let w := gate (data k h) x y S
    ∑ t : Index k h, present S ((board k h).fill (form x false) t) =
    ∑ t : Index k h, present (flip w S) ((board k h).fill (form y false) t) := by
  intro w
  conv_lhs => rw [Fintype.sum_sum_type]
  conv_rhs => rw [Fintype.sum_sum_type]
  rw [inactive w x y]
  apply congrArg (· + _)
  simp only [Edges.fill]
  conv_lhs => rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i _
    exact special_match x y S i
  conv_lhs => rw [Fintype.sum_sum_type]
  conv_rhs => rw [Fintype.sum_sum_type]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    rintro ⟨t,r⟩ _
    fin_cases r <;> exact external w S _ _ _
  conv_lhs => rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i _
    exact extra_match x y S i
  apply sum_congr rfl
  intro i _
  exact other w S x y i

theorem match_all (h : ℕ) (pos : ∀ i, 0 < d i) (lim : ∀ i, d i < 2^(k i + 1))
    (pos' : ∀ i, 0 < b i) (lim' : ∀ i, b i < 2^(k i + 1)) :
    Match (tree h pos lim) (tree h pos' lim') := by
  let x := bits (k:=k) d
  let y := bits (k:=k) b
  let g := data k h
  let p := applyCard g x y
  refine ⟨⟨p,p,Switch.twice g x y,Switch.twice g x y⟩,fun S => ?_⟩
  refine ⟨?_,perm (gate g x y S.val),?_⟩
  · rw [count,count]
    exact all_counts x y S.val
  intro i
  let w := gate g x y S.val
  change i ∈ S.val ↔ phi w i ∈ flip w S.val
  rw [mem_flip,phi2]

def budget (s B : ℕ) := 1 + 5*s + 9*B

omit [DecidableEq I] in
theorem layout {J : Type} [Nonempty I] (l : I → ℕ) (n : ℕ) (d : J → I → ℕ)
    (hk : ∀ i, 1 ≤ l i) (hd : ∀ j i, 0 < d j i ∧ d j i < 2^(l i))
    (hn : budget (Fintype.card I) (∑ i, l i) ≤ n) : Layout n d := by
  let k := fun i => l i - 1
  have eq (i : I) : k i + 1 = l i := Nat.sub_add_cancel (hk i)
  have len : Fintype.card (D k) = ∑ i, l i := by
    simp only [D,Fintype.card_sigma,Fintype.card_fin,eq]
  let h := n - budget (Fintype.card I) (∑ i, l i)
  have pos (j i) := (hd j i).1
  have lim (j i) : d j i < 2^(k i+1) := by rw [eq]; exact (hd j i).2
  have sizeV : Fintype.card (V k h) = n := by
    rw [vertices_count,len]
    exact Nat.add_sub_of_le hn
  have three : 3 ≤ n := by
    have := Fintype.card_pos (α:=I)
    unfold budget at hn
    omega
  exact ⟨V k h,Index k h,inferInstance,inferInstance,inferInstance,
    fun j => tree h (pos j) (lim j),fun j => cut h (pos j) (lim j),
    sizeV,three,fun j => (system h (lim j)).readable (pos j),
    fun _ _ => match_all h _ _ _ _⟩
end OB.Rim.Joint
end
#print axioms OB.Rim.Joint.match_all
#print axioms OB.Rim.Joint.layout

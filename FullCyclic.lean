module
public import FreshSymmetry
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Long
open OB.Rim.Short
variable {k h m : ℕ}
open OB.Switch
variable (hk : 2 ≤ k+1)
theorem count (hp : 0 < m) (hm : m < 2^(k+1)) (S : Finset (Nodes k h)) :
    (actual hk h hp hm).num S = ∑ t : Idx k h, present S (rows k h m t) := by
  rw [num_eq]
  rfl

theorem all_counts (x y : D k → Bool) (S : Finset (Nodes k h)) :
    let w := gate (data k (k+1+h)) x y S
    ∑ t : Idx k h, present S ((board k h).fill (faces x false) t) =
    ∑ t : Idx k h, present (flip w S) ((board k h).fill (faces y false) t) := by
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
  apply sum_congr rfl
  intro i _
  exact other w S x y i

theorem match_all (h : ℕ) {l : ℕ} (hp : 0 < m) (hm : m < 2^(k+1))
    (hq : 0 < l) (hl : l < 2^(k+1)) :
    Match (actual hk h hp hm) (actual hk h hq hl) := by
  let x := bits (k:=k) m
  let y := bits (k:=k) l
  let g := data k (k+1+h)
  let p := applyCard g x y
  refine ⟨⟨p,p,Switch.twice g x y,Switch.twice g x y⟩,fun S => ?_⟩
  refine ⟨?_,perm (gate g x y S.val),?_⟩
  · rw [count,count]
    exact all_counts x y S.val
  intro i
  let w := gate g x y S.val
  change i ∈ S.val ↔ phi w i ∈ flip w S.val
  rw [mem_flip,phi2]

theorem long_layout : ∀ n l : ℕ, 2 ≤ l → 6*l+2 ≤ n →
    Layout n (fun j : Fin (2^l - 1) => fun _ : Unit => j.val + 1) := by
  intro n l hl hn
  obtain _|k := l
  · omega
  let h := n - (6*(k+1)+2)
  let I := Fin (2^(k+1)-1)
  have pos (j : I) : 0 < j.val + 1 := by omega
  have lim (j : I) : j.val + 1 < 2^(k+1) := by have := j.isLt; omega
  exact ⟨Nodes k h,Idx k h,inferInstance,inferInstance,inferInstance,
    fun j => actual hl h (pos j) (lim j),fun j => sliced hl h (pos j) (lim j),
    by rw [show Fintype.card (Nodes k h) = 5*(k+1)+2+(k+1+h) from vertices_count];unfold h;omega,by omega,
    fun j => (diagram hl h (lim j)).readable (pos j),
    fun _ _ => match_all hl h _ _ _ _⟩

theorem common_cyclic (n l : ℕ) (hl : 2 ≤ l) (hn : 6*l+2 ≤ n) :
    Realizes n (fun j : Fin (2^l-1) => ZMod (j.val+1)) :=
  realize (fun _ _ => Nat.succ_pos _) (long_layout n l hl hn) _
    (fun j => ⟨AddEquiv.piUnique (fun _ : Unit => ZMod (j.val+1))⟩)


end OB.Rim.Long
end
#print axioms OB.Rim.Long.long_layout
#print axioms OB.Rim.Long.common_cyclic

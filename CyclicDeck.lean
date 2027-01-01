module
public import CycleSymmetry
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Short
open OB.Sites
variable {k h m : ℕ} (hk : 4 ≤ k+1)

open OB.Switch
theorem num_eq {U T : Type} [Fintype T] [DecidableEq U] (X : Complex U T)
    (S : Finset U) : X.num S = ∑ t, if X.tri t ⊆ S then (1:ℕ) else 0 := by
  change Fintype.card {t : T // X.tri t ⊆ S} = _
  rw [Fintype.card_subtype]
  simp only [sum_boole,Nat.cast_id]

theorem count (hp : 0 < m) (hm : m < 2^(k+1)) (S : Finset (V k h)) :
    (tree hk h hp hm).num S = ∑ t : Index hk h, present S (arrangement hk m t) := by
  rw [num_eq]
  rfl

theorem all_counts (x y : D k → Bool) (S : Finset (V k h)) :
    let w := gate (data k h) x y S
    ∑ t : Index hk h, present S ((net hk).fill (forms hk x false) t) =
    ∑ t : Index hk h, present (flip w S) ((net hk).fill (forms hk y false) t) := by
  intro w
  conv_lhs => rw [Fintype.sum_sum_type]
  conv_rhs => rw [Fintype.sum_sum_type]
  rw [inactive hk w x y]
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
  exact other hk w S x y i

theorem match_all (h : ℕ) {l : ℕ} (hp : 0 < m) (hm : m < 2^(k+1))
    (hq : 0 < l) (hl : l < 2^(k+1)) :
    Match (tree hk h hp hm) (tree hk h hq hl) := by
  let x := bits (k:=k) m
  let y := bits (k:=k) l
  let g := data k h
  let p := applyCard g x y
  refine ⟨⟨p,p,Switch.twice g x y,Switch.twice g x y⟩,fun S => ?_⟩
  refine ⟨?_,perm (gate g x y S.val),?_⟩
  · rw [count,count]
    exact all_counts hk x y S.val
  intro i
  let w := gate g x y S.val
  change i ∈ S.val ↔ phi w i ∈ flip w S.val
  rw [mem_flip,phi2]

theorem short_layout : UShort := by
  intro n l hl hn
  obtain _|k := l
  · omega
  let h := n - (5*(k+1)+2)
  let I := Fin (2^(k+1)-1)
  have pos (j : I) : 0 < j.val + 1 := by omega
  have lim (j : I) : j.val + 1 < 2^(k+1) := by have := j.isLt; omega
  exact ⟨V k h,Index hl h,inferInstance,inferInstance,inferInstance,
    fun j => tree hl h (pos j) (lim j),fun j => cut hl h (pos j) (lim j),
    by rw [vertices_count];unfold h;omega,by omega,
    fun j => (system hl h (lim j)).readable (pos j),
    fun _ _ => match_all hl h _ _ _ _⟩

theorem common_cyclic (n l : ℕ) (hl : 4 ≤ l) (hn : 5*l+2 ≤ n) :
    Realizes n (fun j : Fin (2^l-1) => ZMod (j.val+1)) :=
  realize (fun _ _ => Nat.succ_pos _) (short_layout n l hl hn) _
    (fun j => ⟨AddEquiv.piUnique (fun _ : Unit => ZMod (j.val+1))⟩)

theorem exponential (n : ℕ) (hn : 22 ≤ n) :
    Many n (2^((n-2)/5)-1) := exponential_from_layout short_layout n hn

theorem unbounded (b : ℕ) : ∃ n l, b ≤ l ∧ Many n l :=
  unbounded_from_layout short_layout b

end OB.Rim.Short
end
#print axioms OB.Rim.Short.common_cyclic
#print axioms OB.Rim.Short.exponential
#print axioms OB.Rim.Short.unbounded

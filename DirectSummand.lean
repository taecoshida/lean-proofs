module
public import Endpoint
@[expose] public section

/-! Realize the distance exactly for every pair related by a direct
summand. Both the number of steps and the number of vertices are controlled. -/
open HomotopyTypes HomotopyTypes.Blocks Finset VertexCost Real
namespace Layers
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V]
    {A G H : Type} [AddCommGroup A] [AddCommGroup G] [AddCommGroup H]

def solved (V : Type) [LinearOrder V] [Fintype V] (d : ℕ) (A H : Type)
    [AddCommGroup A] [AddCommGroup H] :=
  ∃ Z : ℕ → Set (Finset V), walk d (dist A H) Z ∧
    RealizesTree d (Z 0) A ∧ RealizesTree d (Z (dist A H)) H ∧
    (∀ i, RealizesTree d (Z i) (Homology (Z i) d)) ∧
    (extra d (Z (dist A H)) (Z 0)).card = dist A H ∧
    (extra d (Z 0) (Z (dist A H))).card = dist A H ∧
    ∀ i j, i ≤ j → j ≤ dist A H → dist (Homology (Z i) d) (Homology (Z j) d) = j-i

theorem shortest {d l : ℕ} {Z : ℕ → Set (Finset V)}
    (hw : walk d l Z) (e : Homology (Z 0) d ≃+ A) (f : Homology (Z l) d ≃+ H) :
    dist A H ≤ l := by
  rw [← dist_equiv e f]
  exact (walking_bound hw (Nat.zero_le l) le_rfl).trans (Nat.sub_le _ _)

variable [Finite A] [Finite G] [Finite H]
theorem construct {r s d q : ℕ} [Fact q.Prime] {m : Fin r → ℕ} {n : Fin s → ℕ}
    (hm : ∀ i, 2 ≤ m i) (hq : ∀ i, q ∣ m i)
    (g : (∀ i, ZMod (m i)) ≃+ G) (h : (∀ i, ZMod (n i)) ≃+ H)
    (a : A ≃+ G × H) (hx : Exchanges V d (joinOrders m n)) : solved V d A H := by
  have : ∀ i, NeZero (m i) := fun i => ⟨by have := hm i; omega⟩
  obtain ⟨Z,B,e,hc,hr,hs⟩ := tree_cube hx
  let v := offLeft (I:=Fin r) (J:=Fin s)
  let u := fun _ : Fin r ⊕ Fin s => false
  have he : (different u v).card = r := distance_left.trans (Fintype.card_fin _)
  obtain ⟨w,h0,h1,hw⟩ := (cube_distance hc u v).1
  rw [he] at h1 hw
  let Y := Z ∘ w
  have hfirst : RealizesTree d (Y 0) A := by
    change RealizesTree d (Z (w 0)) _
    rw [h0]
    exact change_group hs (((start_equiv m n).trans (g.prodCongr h)).trans a.symm)
  have hlast : RealizesTree d (Y r) H := by
    change RealizesTree d (Z (w r)) _
    rw [h1]
    exact change_group (hr _) ((finish_equiv m n).trans h)
  obtain ⟨f⟩ := hfirst.2.2.2.2.2.2.2.1
  obtain ⟨k⟩ := hlast.2.2.2.2.2.2.2.1
  have hf : Finite (Homology (Y 0) d) := Finite.of_injective f f.injective
  have hk : Finite (Homology (Y r) d) := Finite.of_injective k k.injective
  have hd : dist A H = r := by
    refine le_antisymm (shortest (Z:=Y) hw f k) ?_
    rw [dist_equiv a (AddEquiv.refl _),dist_summand,← dist_equiv g (AddEquiv.refl (ZMod 1))]
    simpa only [Fintype.card_fin] using kill_lower m q hq (ZMod 1)
  unfold solved
  rw [hd]
  refine ⟨Y,hw,hfirst,hlast,?_,?_,?_,
    sharp_subpaths (Z:=Y) hw ((dist_equiv f k).trans hd)⟩
  · intro i
    obtain ⟨t⟩ := (hr (w i)).2.2.2.2.2.2.2.1
    exact change_group (hr (w i)) t.symm
  · simp only [Y,Function.comp_apply,h0,h1,cube_extra hc]
    rw [show different v u = different u v by ext; simp [different,ne_comm],he]
  · simp only [Y,Function.comp_apply,h0,h1,cube_extra hc,he]

theorem direct_summand [Nontrivial A] {d : ℕ} (hd : 2 ≤ d) (a : A ≃+ G × H) :
    ∃ N : ℕ, d+1 ≤ N ∧ (N:ℝ) ≤ alpha d A*d + 420*alpha d A*√d ∧ solved (Fin N) d A H := by
  obtain ⟨r,q,m,hq,hm,hdiv,⟨g⟩⟩ := common_prime G
  obtain ⟨s,n,hn,_,⟨h⟩⟩ := group_digits H
  have : Fact q.Prime := ⟨hq⟩
  have hu : ∀ k, 2 ≤ joinOrders m n k := by
    rintro (i|j)
    · exact hm i
    · exact hn j
  obtain ⟨N,hN,hb,hx⟩ := sized hd _ hu
    (((start_equiv m n).trans (g.prodCongr h)).trans a.symm)
  exact ⟨N,hN,hb,construct hm hdiv g h a hx⟩

theorem to_trivial {d : ℕ} (hd : 2 ≤ d) (A : Type) [AddCommGroup A]
    [Finite A] [Nontrivial A] :
    ∃ N : ℕ, d+1 ≤ N ∧ (N:ℝ) ≤ alpha d A*d + 420*alpha d A*√d ∧
      solved (Fin N) d A (ZMod 1) :=
  direct_summand hd (AddEquiv.prodUnique (M:=A) (N:=ZMod 1)).symm
end
end Layers
#print axioms Layers.shortest
#print axioms Layers.construct
#print axioms Layers.direct_summand
#print axioms Layers.to_trivial

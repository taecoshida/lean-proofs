import Midpoints
import BruhatTree
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


open SimpleGraph
abbrev Bary := Vertex ⊕ Edge

def subdivision : SimpleGraph Bary where
  Adj x y := match x,y with
    | .inl a,.inr b => a ∈ b.val
    | .inr b,.inl a => a ∈ b.val
    | _,_ => False
  symm := ⟨by rintro (a|a) (b|b) h <;> exact h⟩
  loopless := ⟨by rintro (a|a) h <;> exact h⟩

def comparison : cosetGraph ≃g subdivision where
  toEquiv := Equiv.sumCongr phi psi
  map_rel_iff' := by
    rintro (a|a) (b|b)
    · exact Iff.rfl
    · exact incident b a
    · exact incident a b
    · exact Iff.rfl

theorem on_old (a : Old) : comparison (.inl a) = .inl (phi a) := rfl
theorem on_mid (m : Mid) : comparison (.inr m) = .inr (psi m) := rfl

theorem subdivision_tree : subdivision.IsTree := comparison.isTree_iff.mp cosetGraph_isTree

theorem act_phi (g : Gam) (a : Old) : act g (phi a) = phi (g • a) := by
  rw [act,Equiv.symm_apply_apply]

theorem preserves (g : Gam) {x y : Vertex} (h : nextTo x y) : nextTo (act g x) (act g y) := by
  obtain ⟨a,rfl⟩ := phi.surjective x
  obtain ⟨b,rfl⟩ := phi.surjective y
  obtain ⟨hn,m,ha,hb⟩ := (neighbor_iff _ _).mp h
  rw [act_phi,act_phi,neighbor_iff]
  exact ⟨fun he => hn (MulAction.injective g he),g • m,
    arithmeticTree_coset.acts g _ _ ha,arithmeticTree_coset.acts g _ _ hb⟩

def moveEdge (g : Gam) (m : Edge) : Edge := by
  refine ⟨act g '' m.val,?_⟩
  obtain ⟨x,y,h,he⟩ := m.property
  exact ⟨_,_,preserves g h,by rw [he,Set.image_pair]⟩

theorem edge_psi (g : Gam) (m : Mid) : moveEdge g (psi m) = psi (g • m) := by
  apply Subtype.ext
  change act g '' ends m = ends (g • m)
  obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective m
  change act g '' ends (h:Mid) = ends ((g*h:Gam):Mid)
  rw [ends_mk,ends_mk,Set.image_pair,act_phi,act_phi,mul_assoc]
  rfl

def move (g : Gam) : Bary → Bary := Sum.map (act g) (moveEdge g)

theorem equivariant (g : Gam) (v : CV) : comparison (g • v) = move g (comparison v) := by
  rcases v with a|m
  · change Sum.inl (phi (g • a)) = Sum.inl (act g (phi a))
    rw [act_phi]
  change Sum.inr (psi (g • m)) = Sum.inr (moveEdge g (psi m))
  rw [edge_psi]

@[instance_reducible] def subdivisionAction : MulAction Gam Bary where
  smul := move
  one_smul x := by
    obtain ⟨a,rfl⟩ := comparison.surjective x
    change move 1 (comparison a) = comparison a
    rw [← equivariant,one_smul]
  mul_smul g h x := by
    obtain ⟨a,rfl⟩ := comparison.surjective x
    change move (g*h) (comparison a) = move g (move h (comparison a))
    rw [← equivariant,← equivariant,← equivariant,mul_smul]

theorem bruhat_tits :
    ∃ F : cosetGraph ≃g subdivision, (∀ g : Gam, ∀ v, F (g • v) = move g (F v)) ∧
      (∀ a : Old, F (.inl a) = .inl (phi a)) ∧
      (∀ m : Mid, F (.inr m) = .inr (psi m)) :=
  ⟨comparison,equivariant,on_old,on_mid⟩

#print axioms subdivision_tree
#print axioms subdivisionAction
#print axioms bruhat_tits
end
end KSProbe.BT

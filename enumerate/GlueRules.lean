import FirstTable
/-! Local extension conditions E1–E3 and fixed-vertex hypotheses suffice.
No choice of parents, local extensions, representatives or fixed points is input. -/
namespace KSProbe.Search
variable {G V : Type*} [Group G] [MulAction G V]

structure Rules (G V : Type*) [Group G] [MulAction G V] where
  root : V
  depth : V → ℕ
  old : V → Prop
  adj : V → V → Prop
  sym : ∀ {x y}, adj x y → adj y x
  rootOld : old root
  kinds : ∀ {x y}, adj x y → (old x ↔ ¬old y)
  zero : depth root = 0
  parentEx : ∀ v, v ≠ root → ∃ w, adj v w ∧ depth v = depth w + 1
  star : ∀ x y w, x ≠ y → depth x ≤ depth y → adj y w → depth y = depth w + 1 →
    ∀ r : G, r ∈ St G x → r ∈ St G y → r ∈ St G w
  same : ∀ {w y z}, ¬old w → adj w y → adj w z → edgeGroup G y w = edgeGroup G z w
  initial : ∃ f, IsKS (St G root) f
  E1 : ∀ y w, old y → adj y w → ∀ f, IsKS (St G y) f →
    ¬ AllOne (edgeGroup G y w) f
  E2 : ∀ y w, old y → adj y w → ∀ f, ¬ AllOne (edgeGroup G y w) f →
    ∃ g, IsKS (St G y) g ∧ AgreeOn (edgeGroup G y w) g f
  E3 : ∀ y w, old y → adj y w → ∀ f : G → Bool, ∃ g, Fits y w f g
  one : ∀ r : G, IsInvol r → ∃ v : V, r • v = v
  two : ∀ r s : G, IsInvol r → IsInvol s → r ≠ s → r*s = s*r →
    ∃ v : V, r ∈ St G v ∧ s ∈ St G v

namespace Rules
variable (d : Rules G V) (o : Orbits G V)
variable [DecidableEq V] [DecidableRel d.adj]
noncomputable section

def up (v : V) := if hv : v = d.root then d.root else
  o.predecessor (fun y w => d.adj y w ∧ d.depth y = d.depth w + 1) v (d.parentEx v hv)

theorem up_ok {v : V} (h : v ≠ d.root) :
    d.adj v (d.up o v) ∧ d.depth v = d.depth (d.up o v) + 1 := by
  rw [up,dite_eq_right h]
  exact o.pred_ok (fun y w => d.adj y w ∧ d.depth y = d.depth w + 1) v (d.parentEx v h)

def safe (v : V) (f : G → Bool) :=
  ¬ d.old v → ¬ AllOne (edgeGroup G (d.up o v) v) f

variable [DecidablePred d.old]
def frame : Frame G V where
  root := d.root
  level := d.depth
  zero := d.zero
  up := d.up o
  lower := fun _ h => (d.up_ok o h).2
  star := by
    intro x y ne le r hx hy
    have h : y ≠ d.root := by
      intro he
      have h' : x ≠ d.root := fun e => ne (e.trans he.symm)
      obtain ⟨z,_,hz⟩ := d.parentEx x h'
      rw [hz,he,d.zero] at le
      exact Nat.not_succ_le_zero _ le
    exact d.star x y _ ne le (d.up_ok o h).1 (d.up_ok o h).2 r hx hy
  tables := o.tableAt
  guard := d.safe o
  initial := d.initial
  safe := fun _ hn => False.elim (hn d.rootOld)
  extend := by
    intro v hv f hf guard
    have a := (d.up_ok o hv).1
    by_cases ho : d.old v
    · have hw := (d.kinds a).mp ho
      have hne : d.up o v ≠ d.root := fun e => hw (e.symm ▸ d.rootOld)
      have h := guard hw
      rw [d.same hw (d.up_ok o hne).1 (d.sym a)] at h
      obtain ⟨g,hg,ag⟩ := d.E2 v _ ho a f h
      exact ⟨⟨g,hg,fun r hr => ag r ⟨hr.2,hr.1⟩⟩,fun _ _ hn => False.elim (hn ho)⟩
    · have hw := (d.kinds (d.sym a)).mpr ho
      refine ⟨d.E3 _ v hw (d.sym a) f,?_⟩
      intro g hg _ hall
      exact d.E1 _ _ hw (d.sym a) f hf (fun r hr hi =>
        (hg.2 r hr hi).symm.trans (hall r hr hi))

def cover : Cover G V where
  vertex := o.vertex
  one := by
    intro r hr
    obtain ⟨v,hv⟩ := d.one r hr
    obtain ⟨i,hi⟩ := o.onto v
    exact ⟨i,by rw [Orbits.vertex,hi]; exact hv⟩
  two := d.two

theorem glue [DecidableEq G] : IsKS (⊤ : Subgroup G) (read (d.frame o) (d.cover o)) :=
  global _ _

end
end Rules
end KSProbe.Search
#print axioms KSProbe.Search.Rules.up_ok
#print axioms KSProbe.Search.Rules.frame
#print axioms KSProbe.Search.Rules.glue

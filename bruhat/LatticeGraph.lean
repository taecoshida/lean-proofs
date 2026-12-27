import OldVertices
import Intermediate
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


open SimpleGraph

def joined (a b : Old) :=
  b ≠ a ∧ ∃ c : Mid, cosetGraph.Adj (.inl a) (.inr c) ∧ cosetGraph.Adj (.inl b) (.inr c)

theorem joined_iff (g : Gam) (b : Old) :
    joined (g:Old) b ↔ ∃ i, b = ((g * RdG i : Gam):Old) := old_neighbors_iff _ _

theorem step (g : Gam) (i : Fin 4) :
    nextTo (phi (g:Old)) (phi ((g * RdG i : Gam):Old)) := by
  have hn := ((joined_iff g _).mpr ⟨i,rfl⟩).1
  have ha := matrix_ok g
  have hb := times ha (D_lift i)
  refine ⟨fun h => hn (phi.injective h.symm),_,_,ha.1,hb.1,phi_mk ha,phi_mk hb,
    contains_iff.mpr ⟨-D i,?_⟩,contains_iff.mpr ⟨D i,rfl⟩⟩
  rw [mul_assoc,mul_neg,D_sq,neg_smul,neg_neg,mul_smul_comm,mul_one]

theorem neighbor_iff (a b : Old) : nextTo (phi a) (phi b) ↔ joined a b := by
  induction a using QuotientGroup.induction_on with
  | _ g =>
    rw [joined_iff]
    constructor
    · intro h
      obtain ⟨B,hb,he⟩ := rep (phi b)
      rw [phi_mk (matrix_ok g),he] at h
      obtain ⟨i,hi⟩ := adjacent_factor h
      refine ⟨i,phi.injective ?_⟩
      rw [he,phi_mk (times (matrix_ok g) (D_lift i)),vertex_eq]
      exact hi
    rintro ⟨i,rfl⟩
    exact step _ _

theorem symm_next : Std.Symm nextTo := by
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := phi.surjective x
  obtain ⟨b,rfl⟩ := phi.surjective y
  rw [neighbor_iff,neighbor_iff]
  rintro ⟨h,c,ha,hb⟩
  exact ⟨Ne.symm h,c,hb,ha⟩

def tree : SimpleGraph Vertex where
  Adj := nextTo
  symm := symm_next
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem transitive (x : Vertex) : ∃ g : Gam, act g (phi ((1:Gam):Old)) = x := by
  obtain ⟨a,rfl⟩ := phi.surjective x
  induction a using QuotientGroup.induction_on with
  | _ g =>
    refine ⟨g,?_⟩
    rw [act,Equiv.symm_apply_apply]
    change phi ((g*1:Gam):Old) = _
    rw [mul_one]

theorem four (x : Vertex) : Nat.card (tree.neighborSet x) = 4 := by
  obtain ⟨a,rfl⟩ := phi.surjective x
  induction a using QuotientGroup.induction_on with
  | _ g =>
    let f : Fin 4 → tree.neighborSet (phi (g:Old)) :=
      fun i => ⟨phi ((g * RdG i : Gam):Old),step g i⟩
    have h : Function.Bijective f := by
      refine ⟨fun i j he => neighbors_distinct g i j (phi.injective (congrArg Subtype.val he)),?_⟩
      rintro ⟨y,hy⟩
      obtain ⟨b,rfl⟩ := phi.surjective y
      obtain ⟨i,rfl⟩ := (joined_iff _ _).mp ((neighbor_iff _ _).mp hy)
      exact ⟨i,rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f h),Nat.card_fin]

#print axioms neighbor_iff
#print axioms four
end
end KSProbe.BT

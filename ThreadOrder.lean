module
public import MultiTest
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Joint

variable {S I A : Type} [Fintype S] [Fintype I] [AddCommGroup A]

structure Chain (S : Type) (a : S) where
  n : ℕ
  pos : Fin (n+1) ≃ S
  start : pos 0 = a

def path (a : S) : Chain S a :=
  let n := Fintype.card S - 1
  have h : Fintype.card S = n+1 := by have := Fintype.card_pos_iff.mpr ⟨a⟩; omega
  let e := (Fintype.equivFinOfCardEq h).symm
  ⟨n,e.trans (Equiv.swap (e 0) a),Equiv.swap_apply_left _ _⟩

namespace Chain
variable {a : S} (p : Chain S a)
def next (i : S) : Option S :=
  Fin.lastCases (motive:=fun _ => Option S) none (fun t => some (p.pos t.succ)) (p.pos.symm i)
def after (x : S → A) (z : A) (i : S) := (Option.map x (p.next i)).getD z

omit [Fintype S] [AddCommGroup A] in
theorem last (x : S → A) (z : A) : p.after x z (p.pos (Fin.last p.n)) = z := by
  simp [after,next]
omit [Fintype S] [AddCommGroup A] in
theorem forward (x : S → A) (z : A) (t : Fin p.n) :
    p.after x z (p.pos t.castSucc) = x (p.pos t.succ) := by simp [after,next]

theorem total (x : S → A) (z : A) : (∑ i, (x i - p.after x z i)) = x a - z := by
  rw [sum_sub_distrib,← p.pos.sum_comp x,← p.pos.sum_comp (p.after x z)]
  rw [Fin.sum_univ_succ (fun t => x (p.pos t)),
    Fin.sum_univ_castSucc (fun t => p.after x z (p.pos t))]
  simp only [p.last,p.forward,p.start]
  abel

omit [Fintype S] in
theorem force (x : S → A) (z : A) (hz : z = 0)
    (h : ∀ t, p.after x z t = 0 → x t = 0) (i : S) : x i = 0 := by
  obtain ⟨t,rfl⟩ := p.pos.surjective i
  induction t using Fin.reverseInduction with
  | last => exact h _ ((p.last x z).trans hz)
  | cast t ih => exact h _ ((p.forward x z t).trans ih)
end Chain

structure Latin (I S : Type) where
  col : I → Equiv.Perm S
  unique : ∀ t, Function.Injective (fun i => col i t)

def latin (le : Fintype.card I ≤ Fintype.card S) : Latin I S := by
  let e := Fintype.equivFin S
  let l := Fintype.equivFin I
  let f : I → S → S := fun i t => e.symm ⟨((e t).val + (l i).val) % Fintype.card S,
    Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨t⟩)⟩
  have hi (i) : Function.Injective (f i) := by
    intro a b h
    exact e.injective ((Packing.latin le).2 (l i) (congrArg Fin.val (e.symm.injective h)))
  refine ⟨fun i => Equiv.ofBijective (f i) (Finite.injective_iff_bijective.mp (hi i)),?_⟩
  intro t a b h
  change f a t = f b t at h
  exact l.injective ((Packing.latin le).1 (e t) (congrArg Fin.val (e.symm.injective h)))
end OB.Rim.Joint
end
#print axioms OB.Rim.Joint.Chain.total
#print axioms OB.Rim.Joint.latin

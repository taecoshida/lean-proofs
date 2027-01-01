module
public import Fits
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
open HomotopyTypes.Blocks Registers
namespace Script
variable {R U W I J : Type} {m n k l : ℕ}

def timed (A : Set U) (n : ℕ) (f : U → ℕ) := (∀ u ∈ A, f u < n) ∧ Set.InjOn f A

def join (A : Set U) (n : ℕ) (f g : U → ℕ) (u : U) :=
  if u ∈ A then f u else n+g u

theorem merge {A A' : Set U} {f g : U → ℕ} (h : timed A n f) (h' : timed A' m g) :
    timed (A ∪ A') (n+m) (join A n f g) := by
  refine ⟨fun i hi => ?_,?_⟩
  · unfold join
    split
    · next ha => have := h.1 i ha;omega
    next ha => exact Nat.add_lt_add_left (h'.1 i (hi.resolve_left ha)) _
  intro i hi j hj eq
  unfold join at eq
  split_ifs at eq with a b b
  · exact h.2 a b eq
  · have := h.1 i a;omega
  · have := h.1 j b;omega
  exact h'.2 (hi.resolve_left a) (hj.resolve_left b) (Nat.add_left_cancel eq)

variable [DecidableEq R] {C : Matrix W U ℤ} {A A' : Set U} {B B' : Set W}
abbrev State (R U : Type) := R → U → ℤ
variable {x y z : State R U}

def Does (C : Matrix W U ℤ) (x y : State R U) (A : Set U) (B : Set W) (m : ℕ) :=
  ∃ n ≤ m, ∃ (op : ℕ → Op R) (v : ℕ → State R U) (f : U → ℕ) (g : W → ℕ) (r : W → R),
    v 0 = x ∧ v n = y ∧ timed A n f ∧ timed B n g ∧
    (∀ u ∈ A, (op (f u)).x = .inr false ∧ (op (f u)).y = .inr true) ∧
    (∀ t < n, ∀ a u, v (t+1) a u =
      (op t).change (fun b => v t b u) (if u ∈ A ∧ t = f u then 1 else 0) a) ∧
    ∀ w ∈ B, v (g w) (r w) = C w

theorem Does.pad (h : Does C x y A B m) (le : m ≤ n) : Does C x y A B n := by
  obtain ⟨a,b,c⟩ := h
  exact ⟨a,b.trans le,c⟩

theorem Does.thenDo (h : Does C x y A B m) (h' : Does C y z A' B' n)
    (hd : Disjoint A A') : Does C x z (A ∪ A') (B ∪ B') (m+n) := by
  obtain ⟨a,ha,o,v,f,g,r,v₀,v₁,hf,hg,hb,hs,ho⟩ := h
  obtain ⟨b,hb',o',v',f',g',r',v₀',v₁',hf',hg',he',hs',ho'⟩ := h'
  let p (t : ℕ) := if t < a then o t else o' (t-a)
  let u (t : ℕ) := if t < a then v t else v' (t-a)
  have l (t) (ht : t ≤ a) : u t = v t := by
    by_cases e : t < a
    · exact ite_eq_left e
    have : t = a := by omega
    simp [u,this,v₀',v₁]
  have s (t) : u (a+t) = v' t := by simp [u]
  have q (t) : p (a+t) = o' t := by simp [p]
  refine ⟨a+b,Nat.add_le_add ha hb',p,u,join A a f f',join B a g g',
    fun w => if w ∈ B then r w else r' w,(l 0 (Nat.zero_le _)).trans v₀,(s b).trans v₁',
    merge hf hf',merge hg hg',?_,?_,?_⟩
  · intro i hi
    by_cases h : i ∈ A
    · rw [join,ite_eq_left h,show p (f i) = o (f i) from ite_eq_left (hf.1 i h)]
      exact hb _ h
    rw [join,ite_eq_right h,q]
    exact he' i (hi.resolve_left h)
  · intro t ht r i
    by_cases he : t < a
    · have hj : (i ∈ A ∪ A' ∧ t = join A a f f' i) ↔ (i ∈ A ∧ t = f i) := by
        by_cases hi : i ∈ A
        · simp [join,hi]
        simp [join,hi,show t ≠ a+f' i by omega]
      rw [l _ he,l _ he.le,show p t = o t from ite_eq_left he]
      simp only [hj]
      exact hs _ he r i
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
    have hj : (i ∈ A ∪ A' ∧ a+t = join A a f f' i) ↔ (i ∈ A' ∧ t = f' i) := by
      by_cases hi : i ∈ A
      · have hn : i ∉ A' := Set.disjoint_left.mp hd hi
        have := hf.1 i hi
        simp [join,hi,hn,show a+t ≠ f i by omega]
      simp [join,hi]
    rw [add_assoc,s,s,q]
    simp only [hj]
    exact hs' t (by omega) r i
  intro w hw
  dsimp only
  by_cases h : w ∈ B
  · rw [join,ite_eq_left h,ite_eq_left h,l _ (hg.1 w h).le]
    exact ho _ h
  rw [join,ite_eq_right h,ite_eq_right h,s]
  exact ho' _ (hw.resolve_left h)

variable [Nonempty R]
def blank (r : R) : Op R := ⟨r,.inr false,.inr true,by simp⟩

theorem skip (C : Matrix W U ℤ) (x : State R U) : Does C x x ∅ ∅ 0 := by
  refine ⟨0,le_rfl,fun _ => blank (Classical.arbitrary R),fun _ => x,fun _ => 0,fun _ => 0,
    fun _ => Classical.arbitrary R,?_⟩
  simp [timed]

theorem history (h : Does C (0 : State R U) 0 Set.univ Set.univ n) :
    ∃ o : Fin n → Op R, Nonempty (History o C) := by
  obtain ⟨a,ha,o,v,f,g,r,v₀,v₁,hf,hg,hb,hs,ho⟩ := h
  let p (t : Fin n) := if t.val < a then o t else blank (Classical.arbitrary R)
  let y (t : ℕ) := if t < a then v t else (0 : State R U)
  have hy (t) (ht : t ≤ a) : y t = v t := by
    by_cases e : t < a
    · exact ite_eq_left e
    simp [y,show t = a by omega,v₁]
  refine ⟨p,⟨{
    source := ⟨fun i => ⟨f i,(hf.1 i trivial).trans_le ha⟩,fun _ _ e => hf.2 trivial trivial (congrArg Fin.val e)⟩
    pick := ⟨fun i => ⟨g i,(hg.1 i trivial).trans_le ha⟩,fun _ _ e => hg.2 trivial trivial (congrArg Fin.val e)⟩
    tap := r
    value := y
    init := fun i u => by rw [hy _ (Nat.zero_le _),v₀];rfl
    birth := ?_
    next := ?_
    result := ?_
  }⟩⟩
  · intro i
    let t : Fin n := ⟨f i,(hf.1 i trivial).trans_le ha⟩
    change (p t).x = .inr false ∧ (p t).y = .inr true
    simpa [t,p,hf.1 i trivial] using hb i trivial
  · intro t r i
    change _ = (p t).change _ (if t = ⟨f i,(hf.1 i trivial).trans_le ha⟩ then 1 else 0) r
    by_cases e : t.val < a
    · rw [hy _ e,hy _ e.le]
      simpa [p,e,Fin.ext_iff] using hs t e r i
    have hn : t.val ≠ f i := by have := hf.1 i trivial;omega
    simp [y,p,e,show ¬ t.val+1 < a by omega,Fin.ext_iff,hn,Op.change,blank,pull]
  intro w i
  change y (g w) (r w) i = _
  rw [hy _ (hg.1 w trivial).le,ho w trivial]
end Script
end Film
end
#print axioms Film.Script.history

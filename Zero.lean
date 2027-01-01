module
public import Charge
@[expose] public section

open Finset HomotopyTypes Interference
namespace N.Frame
variable {n r L : ℕ} [NeZero n] (P : Frame n r L) (b : ℕ → Bool) (T : ∀ s d, Table s d)
lemma nonbot (a : V) : ⊥ ≠ P.w a := by
  have := P.pos a
  intro e
  rw [← e] at this
  exact (lt_irrefl 0 this)
lemma botU : ⊥ ∉ P.U := fun h => (not_lt_of_ge bot_le) (P.high _ h 0)
lemma nob {A} (h : A ⊆ P.U) (p : Edge) : ⊥ ∉ P.face A p := by
  simp [face,P.nonbot, P.outside h P.botU]
def Legal (F : Face n) := F.card = r+2+1 ∧ ⊥ ∉ F
lemma triLeg {i} (hi : i ≤ L) {a u c : V} (ha : a < u) (hu : u < c) :
    Legal (r:=r) (P.tri (P.B i) a u c) := by
  have h : P.w a ∉ P.face (P.B i) (u,c) := by
    simp [face,(P.mono ha).ne,(P.mono (ha.trans hu)).ne,P.no (P.bs hi)]
  unfold Legal tri
  rw [card_insert_of_notMem h,P.fcard (P.bs hi) (show (u,c).1 < (u,c).2 from hu),P.bc hi]
  simp [P.nonbot,P.nob (P.bs hi)]
lemma linkLeg {t} (ht : t < L) (p : Bool) :
    Legal (r:=r) (P.face (P.F (t+1)) (inp (t+1) p)) := by
  refine ⟨?_,P.nob (P.fs ht) _⟩
  rw [P.fcard (P.fs ht) (sorted _ _),P.fc ht]
variable {H : Type} [AddCommGroup H] (g : Face n → H)
structure Null : Prop where
  zero : ∀ q, P.C b T q = 0 → g q = 0
  rel : ∀ F, Legal (r:=r) F → facetSum (P.C b T) F = 0 → facetSum g F = 0
  init : g (P.face (P.B 0) (inp 0 false)) = 0
variable {P b T g}
lemma Null.support (h : P.Null b T g) : P.Support g :=
  fun q e => P.supp b T q (fun z => e (h.zero _ z))
lemma Null.layer (h : P.Null b T g) {i} (hi : i ≤ L)
    (h0 : ∀ p, g (P.face (P.B i) (inp i p)) = 0) :
    ∀ e : Edge, e.1 < e.2 → g (P.face (P.B i) e) = 0 := by
  let f (e : Edge) := if e.1 < e.2 then g (P.face (P.B i) e) else 0
  have all : ∀ e, f e = 0 := by
    apply forward (T (alt i) (b i))
    · intro e he
      unfold f
      split
      next he' =>
        apply h.zero
        rw [P.ce b T hi he',v,he]; simp [lin]
      · rfl
    · intro p
      change f (inp i p) = _
      simp [f,h0]
    · intro a u c hu
      have e := h.rel _ (P.triLeg hi hu.1 hu.2.1) (P.chargeTri b T hi hu)
      rw [P.triSum h.support hi hu.1 hu.2.1] at e
      simp only [f,hu.1,hu.2.1,hu.1.trans hu.2.1,ite_true]
      exact sub_eq_zero.mp (by rw [← neg_eq_zero]; convert e using 1; abel)
  intro e he
  simpa [f,he] using all e
lemma Null.firstX (off2 : ∀ d, (T false d).f (1,3) = 0) (h : P.Null b T g) : g (P.face (P.B 0) (inp 0 true)) = 0 := by
  have j := Nat.zero_le L
  have off : g (P.face (P.B 0) (0,2)) = 0 := by
    apply h.zero
    rw [P.ce b T j (by decide),v,show (0,2) = ((pr (alt 0) false).1,(pr (alt 0) true).1) by rfl,Table.off]
    simp [lin]
  have e := h.rel _ (P.triLeg j (a:=0) (u:=2) (c:=3) (by decide) (by decide)) (P.start b T)
  rw [P.triSum h.support j (by decide) (by decide),off,add_zero] at e
  have z : g (P.face (P.B 0) (1,3)) = 0 := by
    apply h.zero
    rw [P.ce b T j (by decide),v,alt,off2]; simp [lin]
  have a : Tri (T (alt 0) (b 0)).f 0 1 3 := by
    refine ⟨by decide,by decide,?_⟩
    change (T false (b 0)).f (crossE false) = (T false (b 0)).f (pr false false) + (T false (b 0)).f (1,3)
    rw [Table.copy,Table.input,off2,add_zero]; rfl
  have f := h.rel _ (P.triLeg j a.1 a.2.1) (P.chargeTri b T j a)
  rw [P.triSum h.support j a.1 a.2.1,z,show ((0,1):Edge) = inp 0 false by rfl,h.init,add_zero,zero_sub,neg_eq_zero] at f
  rw [f,sub_zero] at e
  exact e
lemma Null.all (off2 : ∀ d, (T false d).f (1,3) = 0) (h : P.Null b T g) :
    ∀ q, g q = 0 := by
  have prop : ∀ i, i ≤ L → ∀ e : Edge, e.1 < e.2 → g (P.face (P.B i) e) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      apply h.layer hi
      intro p
      cases i with
      | zero => cases p; exact h.init; exact h.firstX off2
      | succ t =>
        have u := h.rel _ (P.linkLeg hi p) (P.chargeLink b T hi p)
        rw [P.link h.support hi (sorted _ _),sum_range_succ] at u
        rw [sum_eq_zero (fun j hj => by
          have k := mem_range.mp hj
          rw [ih j k (by omega) _ (sorted _ _),smul_zero]),zero_add] at u
        rcases P.next hi with w|w <;> simpa [w] using u
  intro q
  by_contra ne
  obtain ⟨i,hi,e,he,eq⟩ := h.support q ne
  exact ne (eq ▸ prop i hi e he)
end N.Frame

module
public import Base
public import Path
@[expose] public section

open Finset HomotopyTypes
namespace N
variable {n r L : ℕ}
abbrev Face (n : ℕ) := Finset (Fin n)
structure Frame (n r L : ℕ) where
  U : Face n
  B : ℕ → Face n
  F : ℕ → Face n
  path : Path.Good U r (L+1) B F
  w : V → Fin n
  mono : StrictMono w
  high : ∀ a ∈ U, ∀ b, w b < a
  pos : ∀ a, 0 < (w a).val
namespace Frame
variable (P : Frame n r L)
def face (A : Face n) (p : Edge) := insert (P.w p.1) (insert (P.w p.2) A)
def tri (A : Face n) (a b c : V) := insert (P.w a) (P.face A (b,c))
lemma bs {i} (hi : i ≤ L) : P.B i ⊆ P.U :=
  (P.path.pairs i (Nat.lt_succ_of_le hi)).1.trans (P.path.pairs i (Nat.lt_succ_of_le hi)).2.1
lemma bc {i} (hi : i ≤ L) : (P.B i).card = r := (P.path.pairs i (Nat.lt_succ_of_le hi)).2.2.1
lemma fs {i} (hi : i ≤ L) : P.F i ⊆ P.U := (P.path.pairs i (Nat.lt_succ_of_le hi)).2.1
lemma fc {i} (hi : i ≤ L) : (P.F i).card = r+1 := (P.path.pairs i (Nat.lt_succ_of_le hi)).2.2.2
lemma binj {i j} (hi : i ≤ L) (hj : j ≤ L) (e : P.B i = P.B j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (P.path.later i j h (Nat.lt_succ_of_le hj) (e ▸ (P.path.pairs i (Nat.lt_succ_of_le hi)).1 : P.B j ⊆ P.F i)).elim
  · exact h
  · apply False.elim
    apply P.path.later j i h (Nat.lt_succ_of_le hi)
    rw [e]; exact (P.path.pairs j (Nat.lt_succ_of_le hj)).1
lemma no {A : Face n} (h : A ⊆ P.U) (a : V) : P.w a ∉ A :=
  fun ha => (lt_irrefl _ (P.high _ (h ha) a))
lemma outside {A : Face n} (h : A ⊆ P.U) {b} (hb : b ∉ P.U) : b ∉ A := fun t => hb (h t)
lemma separate {A : Face n} (h : A ⊆ P.U) (p : Edge) : P.face A p ∩ P.U = A := by
  ext x
  simp only [face,mem_inter,mem_insert]
  refine ⟨?_,fun hx => ⟨Or.inr (Or.inr hx),h hx⟩⟩
  rintro ⟨rfl|rfl|v,g⟩
  · exact (P.no (Subset.refl _) _ g).elim
  · exact (P.no (Subset.refl _) _ g).elim
  · exact v
lemma uniq {A D : Face n} (ha : A ⊆ P.U) (hd : D ⊆ P.U) {p q : Edge}
    (hp : p.1 < p.2) (hq : q.1 < q.2) (e : P.face A p = P.face D q) : A = D ∧ p = q := by
  have f (a : V) (t : Edge) (M : Face n) (hm : M ⊆ P.U) :
      P.w a ∈ P.face M t ↔ a = t.1 ∨ a = t.2 := by
    simp [face,P.no hm,P.mono.injective.eq_iff]
  have i := (f p.1 q D hd).mp (e ▸ (f p.1 p A ha).mpr (.inl rfl))
  have j := (f p.2 q D hd).mp (e ▸ (f p.2 p A ha).mpr (.inr rfl))
  refine ⟨by rw [← P.separate ha p,e,P.separate hd],?_⟩
  rcases i with i|i <;> rcases j with j|j
  · exact (hp.ne (i.trans j.symm)).elim
  · exact Prod.ext i j
  · rw [i,j] at hp; exact (lt_asymm hp hq).elim
  · exact (hp.ne (i.trans j.symm)).elim
lemma fcard {A : Face n} (h : A ⊆ P.U) {p : Edge} (hp : p.1 < p.2) :
    (P.face A p).card = A.card+2 := by
  have ne := (P.mono hp).ne
  simp [face,card_insert_of_notMem,P.no h,ne]
variable {H : Type} [AddCommGroup H] {g : Face n → H}
def Support (g : Face n → H) := ∀ q, g q ≠ 0 → ∃ i ≤ L, ∃ e : Edge, e.1 < e.2 ∧ q = P.face (P.B i) e
lemma vanish (h : P.Support g) {q : Face n} (hq : (q ∩ P.U).card ≠ r) : g q = 0 := by
  by_contra ne
  obtain ⟨i,hi,e,_,rfl⟩ := h q ne
  exact hq (by rw [P.separate (P.bs hi),P.bc hi])
lemma inc {A : Face n} (h : A ⊆ P.U) (a : V) : incidence (P.w a) A = 1 := by
  have e : A.filter (· < P.w a) = ∅ := filter_eq_empty_iff.mpr fun x hx => (P.high _ (h hx) a).not_gt
  simp [incidence,e]
lemma triSum (h : P.Support g) {i} (hi : i ≤ L) {a b c : V} (ab : a < b) (bc' : b < c) :
    facetSum g (P.tri (P.B i) a b c) =
    g (P.face (P.B i) (b,c)) - g (P.face (P.B i) (a,c)) + g (P.face (P.B i) (a,b)) := by
  have hu := P.bs hi
  have ab' := P.mono ab
  have bc := P.mono bc'
  have ac := ab'.trans bc
  have aa : P.w a ∉ insert (P.w b) (insert (P.w c) (P.B i)) := by simp [ab'.ne,ac.ne,P.no hu]
  have bb : P.w b ∉ insert (P.w c) (P.B i) := by simp [bc.ne,P.no hu]
  have cc := P.no hu c
  unfold facetSum tri face
  simp only
  rw [sum_insert aa,sum_insert bb,sum_insert cc]
  have rest : ∀ v ∈ P.B i,
      g ((insert (P.w a) (insert (P.w b) (insert (P.w c) (P.B i)))).erase v) = 0 := by
    intro v hv
    apply P.vanish h
    have e : (insert (P.w a) (insert (P.w b) (insert (P.w c) (P.B i)))).erase v ∩ P.U =
        (P.B i).erase v := by
      ext x
      simp only [mem_inter,mem_erase,mem_insert]
      have t := P.no (Subset.refl P.U)
      have d : x ∈ P.B i → x ∈ P.U := fun z => hu z
      specialize t a
      have tb := P.no (Subset.refl P.U) b
      have tc := P.no (Subset.refl P.U) c
      grind
    rw [e,card_erase_of_mem hv]
    have := card_pos.mpr ⟨v,hv⟩
    have := P.bc hi
    omega
  rw [sum_eq_zero (fun v hv => by rw [rest v hv,smul_zero])]
  simp only [erase_insert aa,erase_insert bb,erase_insert cc,
    erase_insert_of_ne ab'.ne,erase_insert_of_ne ac.ne,erase_insert_of_ne bc.ne]
  rw [incidence_insert bb,incidence_insert (show P.w a ∉ insert (P.w c) (P.B i) by simp [ac.ne,P.no hu]),incidence_insert cc,incidence_insert (show P.w a ∉ insert (P.w b) (P.B i) by simp [ab'.ne,P.no hu]),incidence_insert (P.no hu b),incidence_insert cc]
  simp [P.inc hu,ab',bc,ac,ab'.not_gt,bc.not_gt,ac.not_gt]
  <;> abel
end Frame
end N

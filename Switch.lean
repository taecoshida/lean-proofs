module
public import Deck
@[expose] public section

noncomputable section
namespace OB.Switch
open Finset
variable {P I T U : Type} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  [Fintype T] [Fintype U]

abbrev Site (P I : Type) := P ⊕ (I × Bool)
abbrev State (P I : Type) := Finset (Site P I)

structure Data (P I : Type) where
  o : P
  c : I → P
  d : I → P
  reads : I → Finset P

def bit (S : State P I) (v : Site P I) : ℕ := if v ∈ S then 1 else 0
def ext (S : State P I) (p : P) := bit S (.inl p)
def a (S : State P I) (i : I) := bit S (.inr (i,false))
def b (S : State P I) (i : I) := bit S (.inr (i,true))
def gate (g : Data P I) (x y : I → Bool) (S : State P I) (i : I) :=
  decide (x i ≠ y i ∧ ext S g.o = 1 ∧ ext S (g.c i) ≠ ext S (g.d i))

def phi (w : I → Bool) : Site P I → Site P I
  | .inl p => .inl p
  | .inr (i,r) => .inr (i,if w i then !r else r)

omit [Fintype I] [Fintype P] [DecidableEq P] [DecidableEq I] in
theorem phi2 (w : I → Bool) (v : Site P I) : phi w (phi w v) = v := by
  rcases v with p|⟨i,r⟩
  · rfl
  · cases h : w i <;> simp [phi,h]

def perm (w : I → Bool) : Equiv.Perm (Site P I) :=
  ⟨phi w,phi w,phi2 w,phi2 w⟩
def flip (w : I → Bool) (S : State P I) := S.map (perm w).toEmbedding
omit [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I] in
theorem mem_flip (w : I → Bool) (S : State P I) (v : Site P I) :
    v ∈ flip w S ↔ phi w v ∈ S := by
  simp only [flip,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨i,hi,rfl⟩
    change phi w (phi w i) ∈ _
    rwa [phi2]
  · exact fun h => ⟨phi w v,h,phi2 w v⟩

omit [Fintype P] [Fintype I] in
theorem ext_flip (w : I → Bool) (S : State P I) : ext (flip w S) = ext S := by
  funext p; simp [ext,bit,mem_flip,phi]

omit [Fintype P] [Fintype I] in
theorem a_flip (w : I → Bool) (S : State P I) (i : I) :
    a (flip w S) i = if w i then b S i else a S i := by
  cases h : w i <;> simp [a,b,bit,mem_flip,phi,h]
omit [Fintype P] [Fintype I] in
theorem b_flip (w : I → Bool) (S : State P I) (i : I) :
    b (flip w S) i = if w i then a S i else b S i := by
  cases h : w i <;> simp [a,b,bit,mem_flip,phi,h]

def applyCard (g : Data P I) (x y : I → Bool) (S : Cards (Site P I)) :
    Cards (Site P I) :=
  ⟨flip (gate g x y S.val) S.val,
    S.property.1.map,
    fun h => S.property.2 (Finset.map_injective _ (h.trans
      (Finset.map_univ_equiv (perm (gate g x y S.val))).symm))⟩

theorem twice (g : Data P I) (x y : I → Bool) :
    Function.Involutive (applyCard g x y) := by
  intro S
  apply Subtype.ext
  let w := gate g x y S.val
  have hw : gate g x y (flip w S.val) = w := by
    funext i; simp [gate,ext_flip,w]
  change flip (gate g x y (flip w S.val)) (flip w S.val) = S.val
  rw [hw]
  ext i
  rw [mem_flip,mem_flip,phi2]

/-- Contributions of oaJ,obH, followed by all acu,adu,obu. -/
def term (x : Bool) (o c d a b u : ℕ) :=
    o * (if x then a*c+b*d else a*d+b*c) + u * (a*c+a*d+o*b)

theorem step (x y : Bool) (o c d a b u : ℕ)
    (ho : o = 0 ∨ o = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) :
    let w := decide (x ≠ y ∧ o = 1 ∧ c ≠ d)
    term x o c d a b u = term y o c d (if w then b else a) (if w then a else b) u := by
  cases x <;> cases y <;> rcases ho with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hd with rfl|rfl <;> simp [term,add_comm]

abbrev Static (P I : Type) := (P → ℕ) → (I → ℕ) → (I → ℕ) → ℕ
def count (g : Data P I) (base : Static P I) (x : I → Bool) (S : State P I) :=
    base (ext S) (fun i => a S i + b S i) (fun i => a S i * b S i) +
    ∑ i, term (x i) (ext S g.o) (ext S (g.c i)) (ext S (g.d i)) (a S i) (b S i)
      (∑ p ∈ g.reads i, ext S p)

omit [Fintype P] in
theorem preserve (g : Data P I) (base : Static P I) (x y : I → Bool) (S : State P I) :
    count g base x S = count g base y (flip (gate g x y S) S) := by
  let w := gate g x y S
  have ha : (fun i => a (flip w S) i + b (flip w S) i) = fun i => a S i + b S i := by
    funext i; rw [a_flip,b_flip]; cases w i <;> simp [add_comm]
  have hb : (fun i => a (flip w S) i * b (flip w S) i) = fun i => a S i * b S i := by
    funext i; rw [a_flip,b_flip]; cases w i <;> simp [mul_comm]
  have boo : ∀ p, ext S p = 0 ∨ ext S p = 1 := by
    intro p; unfold ext bit; split <;> simp
  unfold count
  rw [ext_flip,ha,hb]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [a_flip,b_flip]
  exact step _ _ _ _ _ _ _ _ (boo _) (boo _) (boo _)

theorem matching (g : Data P I) (base : Static P I) (x y : I → Bool)
    (X : Complex (Site P I) T) (Y : Complex (Site P I) U)
    (hx : X.num = count g base x) (hy : Y.num = count g base y) : Match X Y := by
  let f := applyCard g x y
  refine ⟨⟨f,f,twice g x y,twice g x y⟩,fun S => ?_⟩
  rw [hx,hy]
  refine ⟨preserve g base x y S.val,perm (gate g x y S.val),?_⟩
  intro i
  let w := gate g x y S.val
  change i ∈ S.val ↔ phi w i ∈ flip w S.val
  rw [mem_flip,phi2]
end OB.Switch

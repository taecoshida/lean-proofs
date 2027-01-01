module
public import Gates
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
open HomotopyTypes.Blocks Registers
variable {R H : Type} {s k N w p n : ℕ} {e : Color ↪ Fin w}

abbrev Pool (w p : ℕ) := Fin w ×ₗ Fin p
abbrev Key (R : Type) (N : ℕ) := Fin N × Part R

structure Tape (R : Type) (n s k N w p : ℕ) [NeZero n] (e : Color ↪ Fin w) where
  F : Frame (Fin n) s (Pool w p)
  L : Wide s k N w p e
  idx : Col R ↪ Fin w
  code : Fin N → Op R
  col : ∀ c, idx (hue c) = e c

namespace Tape
variable [NeZero n] (D : Tape R n s k N w p e)

def gate (t : Fin N) : Gate R := ⟨D.code t,D.L.c t,D.L.c (t.val+1),D.L.c_ne _ t.isLt⟩
abbrev S (t : Fin N) := D.L.S t
abbrev b (t : Fin N) (x : Col R) := D.L.b t (D.idx x)
def edge (t : Fin N) (x y : Col R) := D.F.face (D.S t) {D.b t x,D.b t y}
def tri (t : Fin N) (x y z : Col R) := D.F.face (D.S t) {D.b t x,D.b t y,D.b t z}
def row (u : Key R N) :=
  D.edge u.1 ((D.gate u.1).pair u.2).1 ((D.gate u.1).pair u.2).2

theorem read_col {a t : Fin N} {x y : Col R} (h : D.b a x = D.b t y) : x = y := by
  apply D.idx.injective
  rw [← D.L.col_b a (D.idx x),← D.L.col_b t (D.idx y)]
  exact congrArg (fun z => (ofLex z).1) h

theorem separate {a t : Fin N} {x y : Col R} (h : x ≠ y) :
    D.b a x ≠ D.b t y := fun he => h (D.read_col he)

theorem decode {a t : Fin N} {w x y z : Col R} (hyz : y ≠ z)
    (h : D.edge a w x = D.edge t y z) :
    a = t ∧ ((w = y ∧ x = z) ∨ (w = z ∧ x = y)) := by
  obtain ⟨hs,hb⟩ := D.F.face_inj h
  rcases Blocks.Setup.pair_cases (D.separate hyz) hb with ⟨l,r⟩|⟨l,r⟩
  · obtain rfl := D.read_col l
    obtain rfl := D.read_col r
    exact ⟨Fin.ext (D.L.inj _ a.isLt _ t.isLt _ _ (D.idx.injective.ne hyz) hs l r),
      Or.inl ⟨rfl,rfl⟩⟩
  obtain rfl := D.read_col l
  obtain rfl := D.read_col r
  exact ⟨Fin.ext (D.L.inj _ a.isLt _ t.isLt _ _ (D.idx.injective.ne hyz.symm) hs l r),
    Or.inr ⟨rfl,rfl⟩⟩

theorem uniq : Function.Injective D.row := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  obtain ⟨rfl,hh⟩ := D.decode ((D.gate j).valid v) h
  rcases hh with ⟨a,b⟩|⟨a,b⟩
  · exact Prod.ext rfl ((D.gate _).distinct _ _ (Prod.ext a b))
  exact ((D.gate _).oriented _ _ (Prod.ext a b)).elim

theorem row_size (u : Key R N) : ⊥ ∉ D.row u ∧ (D.row u).card = k+2 := by
  refine ⟨D.F.bot_notMem _ _,?_⟩
  rw [row,edge,D.F.face_card,D.L.card_eq _ u.1.isLt,
    card_pair (D.separate ((D.gate _).valid _))]

theorem tri_size {t : Fin N} {x y z : Col R} (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) :
    (D.tri t x y z).card = k+2+1 ∧ ⊥ ∉ D.tri t x y z := by
  refine ⟨?_,D.F.bot_notMem _ _⟩
  rw [tri,D.F.face_card,D.L.card_eq _ t.isLt,card_eq_three.mpr
    ⟨_,_,_,D.separate a,D.separate b,D.separate c,rfl⟩]

variable [AddCommGroup H] (g : Finset (Fin n) → H)
  (hg : ∀ q, q ∉ Set.range D.row → g q = 0)
def read (t : Fin N) (x y : Col R) := D.F.pair g (D.S t) (D.b t x) (D.b t y)

include hg
theorem sparse (m : Finset (Fin s)) (a : Finset (Pool w p)) (ha : a.card ≠ 2) :
    g (D.F.face m a) = 0 := by
  apply hg
  rintro ⟨⟨i,r⟩,he⟩
  have e := (D.F.face_inj he).2
  exact ha (e ▸ card_pair (D.separate ((D.gate i).valid r)))

theorem dead {t : Fin N} {x y : Col R} (hx : ¬ (D.gate t).live x y) :
    D.read g t x y = 0 := by
  have h : g (D.edge t x y) = 0 := by
    apply hg
    rintro ⟨⟨i,r⟩,he⟩
    obtain ⟨rfl,hh⟩ := D.decode ((D.gate i).valid r) he.symm
    rcases hh with ⟨a,b⟩|⟨a,b⟩
    · exact hx ⟨r,Or.inl (Prod.ext a.symm b.symm)⟩
    exact hx ⟨r,Or.inr (Prod.ext b.symm a.symm)⟩
  unfold edge at h
  simp [read,Blocks.Frame.pair,h]

theorem triangle {t : Fin N} {x y z : Col R} (a : x ≠ y) (b : x ≠ z) (c : y ≠ z)
    (h : facetSum g (D.tri t x y z) = 0) :
    D.read g t x y + D.read g t y z = D.read g t x z := by
  have hh := (D.F.facetSum_tri g (fun m u he => D.sparse g hg m u (by omega))
    (D.separate a) (D.separate c) (D.separate b)).mp h
  rw [D.F.pair_symm g (fun x => D.sparse g hg _ _ (by simp)) (D.b t x),add_neg_eq_zero] at hh
  exact hh

end Tape
end Film
end
#print axioms Film.Tape.uniq
#print axioms Film.Tape.triangle

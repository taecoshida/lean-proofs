module
public import LocalStep
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
open HomotopyTypes.Blocks Registers
variable {R H : Type} {s k N w p n : ℕ} {e : Color ↪ Fin w}

namespace Tape
variable [NeZero n] (D : Tape R n s k N w p e)

def previous (t : Fin N) (_h : t.val ≠ 0) : Fin N := ⟨t.val-1,by omega⟩

theorem link (t : Fin N) :
    ∃ z : ℤ, z*z = 1 ∧ ∀ r : R, ∃ F : Finset (Fin n), F.card = k+2+1 ∧ ⊥ ∉ F ∧
      ∀ (H : Type) [AddCommGroup H] (g : Finset (Fin n) → H),
      (∀ q, q ∉ Set.range D.row → g q = 0) →
      facetSum g F = 0 →
      D.incoming g t r = if h : t.val = 0 then 0 else z • D.outgoing g (previous t h) r := by
  by_cases h : t.val = 0
  · refine ⟨1,by decide,fun r => ⟨D.initial t r,(D.init_size t r).1,(D.init_size t r).2,?_⟩⟩
    intro H _ g hg hf
    rw [dite_eq_left h]
    exact D.reset g hg t r hf
  simp only [dite_eq_right h]
  exact D.transport (previous t h) t (by simp only [previous];omega)

def z (t : Fin N) := (D.link t).choose
def hand (t : Fin N) (r : R) := ((D.link t).choose_spec.2 r).choose
theorem hand_size (t : Fin N) (r : R) :
    (D.hand t r).card = k+2+1 ∧ ⊥ ∉ D.hand t r :=
  ⟨((D.link t).choose_spec.2 r).choose_spec.1,((D.link t).choose_spec.2 r).choose_spec.2.1⟩

def eps (a : ℕ) : ℤ := ∏ j ∈ range (a+1), if h : j < N then D.z ⟨j,h⟩ else 1
theorem eps_sq (a : ℕ) : D.eps a * D.eps a = 1 := by
  rw [eps,← prod_mul_distrib]
  apply prod_eq_one
  intro j _
  split
  · exact (D.link _).choose_spec.1
  rfl

theorem eps_step (t : Fin N) (h : t.val ≠ 0) :
    D.eps t = D.z t * D.eps (previous t h).val := by
  rw [eps,prod_range_succ,dite_eq_left t.isLt,mul_comm,eps,
    show (previous t h).val+1 = t.val by simp [previous];omega]

variable [DecidableEq R]
def face : Key R N → Finset (Fin n)
  | (t,.inl r) => D.hand t r
  | (t,.inr (.inl r)) => D.store t r
  | (t,.inr (.inr a)) => D.work t a

theorem size (x : Key R N) : (D.face x).card = k+2+1 ∧ ⊥ ∉ D.face x := by
  rcases x with ⟨t,r|r|a⟩
  · exact D.hand_size t r
  · exact D.store_size t r
  exact D.work_size t a

variable [AddCommGroup H] (g : Finset (Fin n) → H)
  (hg : ∀ q, q ∉ Set.range D.row → g q = 0)

def regular (t : Fin N) := ∀ u, u ≠ tmp 0 → facetSum g (D.face (t,u)) = 0

include hg
theorem load (t : Fin N) (hr : D.regular g t) (r : R) :
    D.incoming g t r =
    if h : t.val = 0 then 0 else D.z t • D.outgoing g (previous t h) r :=
  ((D.link t).choose_spec.2 r).choose_spec.2.2 H g hg (hr (pre r) (by simp [pre,tmp]))

theorem write (t : Fin N) (hr : D.regular g t) (r : R) :
    D.outgoing g t r = if r = (D.code t).dst then D.flow g t (tmp 0) else D.incoming g t r :=
  D.save g hg t (fun a ha => hr (tmp a) (by simp [tmp,ha]))
    (fun a => hr (post a) (by simp [post,tmp])) r

theorem forced (h : ∀ p, facetSum g (D.face p) = 0) (p : Key R N) : g (D.row p) = 0 := by
  have hr (t) : D.regular g t := fun u _ => h (t,u)
  have hz (t) (hi : D.incoming g t = 0) : D.flow g t (tmp 0) = 0 := by
    rw [D.sub g hg t (h (t,tmp 0)),hi]
    cases (D.code t).x <;> cases (D.code t).y <;> simp [pull]
  have ha (t : Fin N) : D.incoming g t = 0 ∧ D.outgoing g t = 0 := by
    induction t using WellFounded.induction (measure (fun a : Fin N => a.val)).wf with
    | h t ih =>
      have hi : D.incoming g t = 0 := by
        funext r
        rw [D.load g hg t (hr t)]
        split
        · rfl
        next hn =>
          rw [(ih (previous t hn) (by change (previous t hn).val < t.val; simp [previous];omega)).2,
            Pi.zero_apply,smul_zero]
      refine ⟨hi,?_⟩
      funext r
      rw [D.write g hg t (hr t),hz t hi,hi]
      simp
  have hp : D.flow g p.1 p.2 = 0 := by
    rcases p with ⟨t,a|a|u⟩
    · exact congrFun (ha t).1 a
    · exact congrFun (ha t).2 a
    exact (D.copy g hg t (fun i _ => h (t,tmp i)) u).trans (hz t (ha t).1)
  unfold flow read Blocks.Frame.pair at hp
  unfold row edge
  split at hp
  · exact hp
  exact neg_eq_zero.mp hp

omit hg in
theorem board [Fintype R] : ∃ M : Board n (k+2) (Key R N), M.r = D.row ∧ M.c = D.face :=
  assemble D.uniq D.row_size D.size (fun _ _ g hg => D.forced g hg)

end Tape
end Film
end
#print axioms Film.Tape.board

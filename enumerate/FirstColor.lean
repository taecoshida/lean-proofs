import LocalSearch
/-! Deterministic recursion on the depth and consistency on all overlaps. -/
namespace KSProbe.Search
variable {G V : Type*} [Group G] [MulAction G V]

structure Frame (G V : Type*) [Group G] [MulAction G V] where
  root : V
  up : V → V
  level : V → ℕ
  zero : level root = 0
  lower : ∀ v, v ≠ root → level v = level (up v) + 1
  star : ∀ x y, x ≠ y → level x ≤ level y → ∀ r : G,
    r ∈ St G x → r ∈ St G y → r ∈ St G (up y)
  tables : ∀ v : V, Table G v
  guard : V → (G → Bool) → Prop
  initial : ∃ f, IsKS (St G root) f
  safe : ∀ f, guard root f
  extend : ∀ v, v ≠ root → ∀ f, IsKS (St G (up v)) f → guard (up v) f →
    (∃ g, Fits (up v) v f g) ∧ ∀ g, Fits (up v) v f g → guard v g

namespace Frame
variable [DecidableEq G] [DecidableEq V] (d : Frame G V)

def build : ℕ → V → G → Bool
  | 0, _ => start (d.tables d.root)
  | k+1, v => nextColor (d.tables v) (d.up v) (build k (d.up v))

def color (v : V) := d.build (d.level v) v

theorem main (v : V) : IsKS (St G v) (d.color v) ∧ d.guard v (d.color v) ∧
    (v ≠ d.root → AgreeOn (edgeGroup G (d.up v) v) (d.color v) (d.color (d.up v))) := by
  suffices ∀ k w, d.level w = k → IsKS (St G w) (d.color w) ∧ d.guard w (d.color w) ∧
      (w ≠ d.root → AgreeOn (edgeGroup G (d.up w) w) (d.color w) (d.color (d.up w)))
    from this _ _ rfl
  intro k
  induction k with
  | zero =>
    intro w hw
    have h : w = d.root := by
      by_cases h : w = d.root
      · exact h
      · exact False.elim (Nat.succ_ne_zero _ ((d.lower w h).symm.trans hw))
    subst w
    refine ⟨?_,d.safe _,fun e => False.elim (e rfl)⟩
    rw [color,d.zero,build]
    exact start_ok _ d.initial
  | succ k ih =>
    intro w hw
    have h : w ≠ d.root := fun he => Nat.succ_ne_zero _ (hw.symm.trans
      ((congrArg d.level he).trans d.zero))
    have hu := Nat.succ.inj ((d.lower w h).symm.trans hw)
    obtain ⟨p,q,_⟩ := ih _ hu
    obtain ⟨ex,ok⟩ := d.extend w h _ p q
    have hf : Fits (d.up w) w (d.color (d.up w)) (d.color w) := by
      unfold color
      rw [d.lower w h,build]
      exact next_ok _ _ _ ex
    exact ⟨hf.1,ok _ hf,fun _ => hf.2⟩

theorem agree (x y : V) :
    AgreeOn (edgeGroup G x y) (d.color x) (d.color y) := by
  have aux : ∀ n u v, d.level u + d.level v = n → d.level u ≤ d.level v →
      AgreeOn (edgeGroup G u v) (d.color u) (d.color v) := by
    intro n
    induction n with
    | zero =>
      intro u v he _ r _ _
      have hz : ∀ w, d.level w = 0 → w = d.root := by
        intro w h
        by_cases hw : w = d.root
        · exact hw
        · exact False.elim (Nat.succ_ne_zero _ ((d.lower w hw).symm.trans h))
      obtain ⟨a,b⟩ := Nat.add_eq_zero_iff.mp he
      rw [hz _ a,hz _ b]
    | succ n ih =>
      intro u v he hl r hr ir
      by_cases eq : u = v
      · rw [eq]
      have hv : v ≠ d.root := by
        intro e
        rw [e,d.zero] at hl he
        rw [Nat.eq_zero_of_le_zero hl] at he
        exact Nat.succ_ne_zero _ he.symm
      have hx := d.star u v eq hl r hr.1 hr.2
      have hc := (d.main v).2.2 hv r ⟨hx,hr.2⟩ ir
      rw [hc]
      rw [d.lower v hv,Nat.add_succ] at he
      have hy := Nat.succ.inj he
      cases Nat.le_total (d.level u) (d.level (d.up v)) with
      | inl le => exact ih _ _ hy le r ⟨hr.1,hx⟩ ir
      | inr le => exact (ih _ _ ((Nat.add_comm _ _).trans hy) le r ⟨hx,hr.1⟩ ir).symm
  intro r hr ir
  cases Nat.le_total (d.level x) (d.level y) with
  | inl le => exact aux _ x y rfl le r hr ir
  | inr le => exact (aux _ y x rfl le r ⟨hr.2,hr.1⟩ ir).symm
end Frame
end KSProbe.Search
#print axioms KSProbe.Search.Frame.main
#print axioms KSProbe.Search.Frame.agree

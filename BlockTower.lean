module
public import BlockBypass
@[expose] public section

open Finset Ordered Unpin PinnedSource Links MeasureTheory
open scoped Classical
namespace Renormalization
noncomputable section
variable {d t r j n : ℕ} {x y z : Site d} {η ξ : Config d}

def liftBlock (hd : 2 ≤ d) (ht : 1 ≤ t) (B : Block d t) : Block d (64*t) where
  pick x ω := B.pick (focus B x ω) ω
  good := sparse B
  near x ω := concat (B.near _ _) (offset B x ω) (by omega)
  read x ω ν h := by
    have hc : clean B x ω ↔ clean B x ν := by
      unfold clean
      exact forall_congr' fun z => forall_congr' fun hz =>
        B.localGood z ω ν fun w hw => h w (concat hw hz (by omega))
    have he : focus B x ω = focus B x ν := by simp only [focus,hc]
    rw [he]
    exact B.read _ _ _ fun w hw => h w (concat hw (offset B x ν) (by omega))
  localGood x ω ν h := by
    unfold sparse
    refine forall_congr' fun u => forall_congr' fun v => forall_congr' fun hu =>
      forall_congr' fun hv => ?_
    have eq (z : Site d) (hz : inside z x (32*t)) := B.localGood z ω ν
      fun w hw => h w (concat hw hz (by omega))
    rw [eq u hu,eq v hv]
  join x y ω hy hx hy' := connect B hd ht hx
    (fun i => (offset B x ω i).trans (by omega)) (concat (offset B y ω) hy (by omega))
    (sanctuary B hd ht hx) (sanctuary B hd ht hy')

def extent (r : ℕ) : ℕ → ℕ
  | 0 => r
  | k+1 => 64*extent r k

theorem extent_gt (hr : 1 ≤ r) (k : ℕ) : k < extent r k := by
  induction k with
  | zero => exact hr
  | succ k ih => rw [extent]; omega

def tower (hd : 2 ≤ d) (hr : 1 ≤ r) (B : Block d r) : (k : ℕ) → Block d (extent r k)
  | 0 => B
  | k+1 => liftBlock hd (by have := extent_gt hr k; omega) (tower hd hr B k)

theorem exceeds (hr : 1 ≤ r) (a : ℕ) : ∃ n : ℕ, a < 4*extent r (n+1) :=
  ⟨a,by have := extent_gt hr (a+1); omega⟩

def level (hr : 1 ≤ r) (a : ℕ) := Nat.find (exceeds hr a)

theorem brackets (hr : 1 ≤ r) {a : ℕ} (ha : 4*r ≤ a) :
    4*extent r (level hr a) ≤ a ∧ a < 4*extent r (level hr a+1) := by
  refine ⟨?_,Nat.find_spec (exceeds hr a)⟩
  cases he : level hr a with
  | zero => exact ha
  | succ k =>
    have h := Nat.find_min (exceeds hr a) (m:=k) (show k < level hr a by omega)
    exact le_of_not_gt h

theorem consecutive (hr : 1 ≤ r) {a : ℕ} (hj : 4*r ≤ j) (ha : j ≤ a) (ha' : a ≤ j+1) :
    level hr a = level hr j ∨ level hr a = level hr j + 1 := by
  have h₁ := (brackets hr (hj.trans ha)).2
  have h₂ := (brackets hr hj).2
  have lo : level hr j ≤ level hr a :=
    Nat.find_min' (exceeds hr j) (ha.trans_lt h₁)
  have hi : level hr a ≤ level hr j + 1 := by
    apply Nat.find_min' (exceeds hr a)
    rw [extent]
    omega
  omega

variable (hd : 2 ≤ d) (hr : 1 ≤ r) (B : Block d r)

def selector : Selector d where
  site u a ω := if 4*r ≤ a then (tower hd hr B (level hr a)).pick u ω else u
  close u a ω := by
    split
    next ha =>
      intro i
      exact ((tower hd hr B _).near u ω i).trans (by have := (brackets hr ha).1; omega)
    exact selfIn _ _
  localize u a ω ν h := by
    split
    next ha =>
      apply Block.read
      exact fun v hv => h v fun i => by have := hv i; have := (brackets hr ha).1; omega
    rfl

theorem stable {a : ℕ} (hj : 4*r ≤ j) (ha : j ≤ a) (ha' : a ≤ j+1)
    (g : clean (tower hd hr B (level hr j)) x η) :
    (selector hd hr B).site x a η = (tower hd hr B (level hr j)).pick x η := by
  simp only [selector,ite_eq_left (hj.trans ha)]
  rcases consecutive hr hj ha ha' with h|h
  · rw [h]
  rw [h,tower]
  simp only [liftBlock,focus,ite_eq_left g]

theorem joint_tower {a b : ℕ} (hj : 4*r ≤ j) (hy : inside y x 1)
    (ha : j ≤ a) (ha' : a ≤ j+1) (hb : j ≤ b) (hb' : b ≤ j+1)
    (g : ∀ z, inside z x (3*extent r (level hr j)) → (tower hd hr B (level hr j)).good z η) :
    joint (selector hd hr B) x y a b j η := by
  have ht := extent_gt hr (level hr j)
  have ht' := (brackets hr hj).1
  have gx : clean (tower hd hr B (level hr j)) x η :=
    fun z hz => g z fun i => (hz i).trans (by omega)
  have gy : clean (tower hd hr B (level hr j)) y η :=
    fun z hz => g z (concat hz hy (by omega))
  rw [joint,stable hd hr B hj ha ha' gx,stable hd hr B hj hb hb' gy]
  refine enlarge ?_ _ ((tower hd hr B _).join x y η hy (gx _ (selfIn _ _)) (gy _ (selfIn _ _)))
  intro z hz
  obtain ⟨hz',he⟩ := clip_inside hz
  have hi : inside z x (j/2) := fun i => (hz' i).trans (by omega)
  simp [trim,hi,he]

#print axioms joint_tower
end
end Renormalization

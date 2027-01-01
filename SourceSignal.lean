module
public import Motion
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
open HomotopyTypes.Blocks Registers
variable {R H : Type} {s k N w p n : ℕ} {e : Color ↪ Fin w}

namespace Tape
variable [NeZero n] (D : Tape R n s k N w p e)

theorem first_sign (g : Finset (Fin n) → ℤ) (t : Fin N)
    (hg : ∀ q, q ∉ Set.range D.row → g q = 0)
    (hx : (D.code t).x = .inr false) (hy : (D.code t).y = .inr true)
    (he : facetSum g (D.work t 0) = 1) :
    D.flow g t (tmp 0) * D.flow g t (tmp 0) = 1 := by
  let x := D.b t (D.X t)
  let y := D.b t (D.Y t)
  let z := D.b t (D.enter t)
  have hxy : x ≠ y := D.separate (D.xy t)
  have hxz : x ≠ z := D.separate (by simp [X,src,enter,hue])
  have hyz : y ≠ z := D.separate (by simp [Y,src,enter,hue])
  have hz (a : Pin R) (ha : ∃ b, a = .inr b) : g (D.edge t (src a) (D.enter t)) = 0 := by
    obtain ⟨b,rfl⟩ := ha
    have hh := D.dead g hg ((D.gate t).ghost b)
    unfold read Blocks.Frame.pair at hh
    unfold edge enter
    split at hh
    · exact hh
    exact neg_eq_zero.mp hh
  have ha : g (D.F.face (D.S t) {x,z}) = 0 := hz _ ⟨_,hx⟩
  have hb : g (D.F.face (D.S t) {y,z}) = 0 := hz _ ⟨_,hy⟩
  let w := ({x,y,z} : Finset (Pool w p))
  have hc : w.card = 3 := card_eq_three.mpr ⟨_,_,_,hxy,hxz,hyz,rfl⟩
  change facetSum g (D.F.face (D.S t) w) = 1 at he
  rw [D.F.facetSum_face,sum_eq_zero (fun i _ => by rw [D.sparse g hg _ _ (by omega),smul_zero]),
    zero_add,sum_eq_single_of_mem z (by simp [w])] at he
  · have hv : w.erase z = {x,y} := by ext a; simp [w];grind
    rw [hv,smul_eq_mul] at he
    have hv' : g (D.F.face (D.S t) {x,y}) ∣ 1 := ⟨_,he.symm.trans (mul_comm _ _)⟩
    have hs := Int.isUnit_iff.mp (isUnit_of_dvd_one hv')
    change (if x < y then g (D.F.face (D.S t) {x,y}) else -g (D.F.face (D.S t) {x,y})) *
      (if x < y then g (D.F.face (D.S t) {x,y}) else -g (D.F.face (D.S t) {x,y})) = 1
    rcases hs with h|h <;> rw [h] <;> split <;> norm_num
  intro a hw hne
  simp [w,hne] at hw
  rcases hw with rfl|rfl
  · have hh : w.erase x = {y,z} := by ext i; simp [w];grind
    rw [hh,hb,smul_zero]
  have hh : w.erase y = {x,z} := by ext i; simp [w];grind
  rw [hh,ha,smul_zero]

def orient (t : Fin N) (r : R) : ℤ :=
  if D.b t (reg r) < D.b t (D.enter t) then 1 else -1

theorem orient_sq (t : Fin N) (r : R) : D.orient t r * D.orient t r = 1 := by
  unfold orient; split <;> norm_num

theorem orient_eq (g : Finset (Fin n) → ℤ) (t : Fin N) (r : R) :
    g (D.row (t,pre r)) = D.orient t r * D.incoming g t r := by
  change g (D.edge t (reg r) (D.enter t)) = D.orient t r * D.read g t (reg r) (D.enter t)
  unfold edge orient read Blocks.Frame.pair
  split <;> simp
end Tape
end Film
end
#print axioms Film.Tape.first_sign

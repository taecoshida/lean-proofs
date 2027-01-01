module
public import Array
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

open Seeds
variable {i j h N m k : ℕ} {e : Site d}

def lane (k s r : ℕ) (x e : Site d) (η : Config d) :=
  ∃ a, inside a x s ∧ ∃ b, inside b (x + embed (8*r) e) s ∧
    b ∈ cluster (clip η x (16*r+8*k*r)) a

theorem lane_moves (a : Site d) (h : ∀ v, ξ (v+a) = η v)
    (hs : lane k s r x e η) : lane k s r (x+a) e ξ := by
  obtain ⟨b,hb,c,hc,hbc⟩ := hs
  refine ⟨_,move_in a hb,_,?_,(translated a h).mp hbc⟩
  rw [add_right_comm x]
  exact move_in a hc

theorem lane_missing (p : unitInterval) (x e : Site d) (k s r : ℕ) :
    (law d p).real {η | ¬lane k s r x e η} =
    (law d p).real {η | ¬lane k s r 0 e η} := by
  apply same p (fun x η => ¬lane k s r x e η) _ x
  intro z η ξ a h hf he
  have hh (v : Site d) : η (v + -a) = ξ v := by simpa using (h (v + -a)).symm
  exact hf (by simpa using lane_moves (-a) hh he)

def width (h N : ℕ) := (16+h)*N

theorem delta_centre (hij : i < j) (n : ℕ) (e : Site d) :
    centre n j e = centre n i e + embed (8*((j-i)*n)) e := by
  funext z
  simp only [centre,embed,Pi.add_apply]
  push_cast [Nat.cast_sub hij.le]
  ring

theorem lane_of_pair (hi : i < N) (hj : j < N) (hp : pairOK s h N n (i,j) (seen T η))
    (e : Dir d) : lane (width h N) s ((j-i)*n) (centre n i e.val) e.val η := by
  obtain ⟨z,hz,hz'⟩ := hp.2 e
  obtain ⟨a,ha,ha'⟩ := live_path hz
  obtain ⟨b,hb,hb'⟩ := live_path hz'
  unfold lane
  rw [← delta_centre hp.1]
  refine ⟨a,ha,b,hb,?_⟩
  let R := 16*((j-i)*n)+8*width h N*((j-i)*n)
  have hl : 8*(N*n) + 8*(N*n) + h*(N*n) ≤ R := by
    have h1 : n ≤ (j-i)*n := Nat.le_mul_of_pos_left _ (by have : i < j := hp.1;omega)
    have h2 := Nat.mul_le_mul_left (width h N) h1
    unfold R
    rw [show 8*width h N*((j-i)*n) = 8*(width h N*((j-i)*n)) by ring]
    rw [show 8*(N*n)+8*(N*n)+h*(N*n) = width h N*n by unfold width; ring]
    omega
  have h1 : inside (centre n j e.val) (centre n i e.val) (8*(N*n) + 8*(N*n)) :=
    concat (centre_bound e hj n) (Links.flip (centre_bound e hi n)) le_rfl
  have h2 : inside (centre n i e.val) (centre n i e.val) (8*(N*n) + 8*(N*n)) := selfIn _ _
  refine enlarge ?_ _ (splice (expand h2 hl ha') (back (expand h1 hl hb')))
  intro v hv
  obtain ⟨hv,ho⟩ := clip_inside hv
  have he := (visible.mp (lit.mp ho)).2
  simpa [clip,he] using hv

theorem likely (hi : i < N) (hj : j < N) :
    wide_missing (width h N) d p s ((j-i)*n) ≤
      (↑(#(box (0 : Site d) 1)) : ℝ) * pr T p (fun A => ¬pairOK s h N n (i,j) A) := by
  apply failure_union p _ (fun e => {η | ¬lane (width h N) s ((j-i)*n) 0 e η})
  · intro η he
    change ¬wide_spanAt _ _ _ _ _ at he
    unfold wide_spanAt at he
    push Not at he
    obtain ⟨e,he,_,hn⟩ := he
    exact ⟨e,box_mem.mpr he,by change ¬lane _ _ _ _ _ _; unfold lane;push Not; exact hn⟩
  intro e he
  rw [← lane_missing p (centre n i e) e,← window]
  exact measureReal_mono fun η hη h' => hη (lane_of_pair hi hj h' ⟨e,he⟩)


end
end Shore
#print axioms Shore.likely

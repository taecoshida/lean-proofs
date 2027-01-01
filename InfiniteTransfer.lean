module
public import EnergyBound
@[expose] public section

/-! A common bound on arbitrarily large single-pin cubes transfers
with exactly the same constant to any nonempty finite pin set. -/
open Finset PinnedSource Ordered
open scoped Classical
namespace BoxTransfer
noncomputable section
variable {n d r : ℕ} {e : Fin n ↪ Site d} {S U : Finset (Site d)} {s : Site d}
  {f : Config d → ℝ}

def radius (s : Site d) (U : Finset (Site d)) :=
  U.sup fun x => univ.sup fun i => ((x-s) i).natAbs

theorem covers (hs : s ∈ S) (hf : ∀ η ξ, (∀ x ∈ U, η x = ξ x) → f η = f ξ)
    (he : Set.range e = freeBox d r) (hr : radius s U ≤ r) : supported (shift e s) S f := by
  intro η ξ h
  apply hf
  intro x hx
  by_cases hm : x ∈ S
  · simp [pin,hm]
  have hn : x-s ≠ 0 := fun hz => hm ((sub_eq_zero.mp hz).symm ▸ hs)
  have hu : x-s ∈ freeBox d r := by
    refine ⟨hn,fun i => ?_⟩
    apply le_trans _ hr
    exact (le_sup (f:=fun j => ((x-s) j).natAbs) (mem_univ i)).trans
      (le_sup (f:=fun y => univ.sup fun j => ((y-s) j).natAbs) hx)
  rw [← he] at hu
  obtain ⟨i,hi⟩ := hu
  have heq : shift e s i = x := (congrArg (· + s) hi).trans (sub_add_cancel _ _)
  simpa only [heq,pin,ite_eq_right hm] using (show pin S η (shift e s i) =
    pin S ξ (shift e s i) from by simp only [pin,h i])

def onBox (d r : ℕ) (p : unitInterval) (a : ℝ) :=
  ∃ e : Fin (m d r) ↪ Site d, Set.range e = freeBox d r ∧
    ∀ g, a * box_variance p g ≤ box_energy p e g

def uniformBoxes (d : ℕ) (p : unitInterval) (a : ℝ) :=
  ∀ R : ℕ, ∃ r, R ≤ r ∧ onBox d r p a

variable (p : unitInterval)

theorem transfer (hs : s ∈ S) (hf : ∀ η ξ, (∀ x ∈ U, η x = ξ x) → f η = f ξ)
    (hr : radius s U ≤ r) {a : ℝ} (h : onBox d r p a) :
    a * PinnedSource.variance S p f ≤ PinnedSource.energy S p f := by
  obtain ⟨e,he,hg⟩ := h
  have hl := covers hs hf he hr
  rw [variance_eq p hl]
  exact (hg _).trans (energy_le p hs hl)

theorem support_bound (hd : 1 ≤ d) (hp : 0 < (p:ℝ)) (hs : s ∈ S)
    (hf : ∀ η ξ, (∀ x ∈ U, η x = ξ x) → f η = f ξ)
    (hr : radius s U ≤ r) (hr' : 1 ≤ r) :
    (p:ℝ)^m d r / m d r * PinnedSource.variance S p f ≤ PinnedSource.energy S p f := by
  obtain ⟨e,he,_,hg⟩ := finite_box hd hr' p hp
  exact transfer p hs hf hr ⟨e,he,hg⟩

theorem gap_bound (hd : 1 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    {a : ℝ} (h : uniformBoxes d p a) (hs : S.Nonempty) : a ≤ gap S p := by
  have : Infinite (Site d) := Infinite.of_injective (fun z : ℤ => fun _ : Fin d => z)
    (fun _ _ he => congrFun he ⟨0,hd⟩)
  obtain ⟨x,hx⟩ := S.eventually_cofinite_notMem.exists
  obtain ⟨s,hs⟩ := hs
  refine le_csInf ⟨_,trial S p hp hp' x hx⟩ ?_
  rintro _ ⟨g,⟨U,hU⟩,hv,rfl⟩
  obtain ⟨r,hr,hb⟩ := h (radius s U)
  exact (le_div_iff₀ hv).mpr (transfer p hs hU hr hb)

theorem positive_of_boxes (hd : 1 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (h : ∃ a : ℝ, 0 < a ∧ uniformBoxes d p a) :
    ∀ S : Finset (Site d), S.Nonempty → 0 < gap S p := by
  obtain ⟨_,ha,hb⟩ := h
  exact fun _ hs => ha.trans_le (gap_bound p hd hp hp' hb hs)

end
end BoxTransfer
#print axioms BoxTransfer.transfer
#print axioms BoxTransfer.support_bound
#print axioms BoxTransfer.gap_bound
#print axioms BoxTransfer.positive_of_boxes

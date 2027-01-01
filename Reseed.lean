module
public import ReachSites
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

def patch (R A B : World d) := (A ∩ R) ∪ (B \ R)
@[simp] theorem patch_mem : x ∈ patch S A B ↔ x ∈ A ∧ x ∈ S ∨ x ∈ B ∧ x ∉ S := by simp [patch]
theorem patch_on (hx : x ∈ S) : x ∈ patch S A B ↔ x ∈ A := by simp [hx]
theorem patch_off (hx : x ∉ S) : x ∈ patch S A B ↔ x ∈ B := by simp [hx]
theorem patch_sub (ha : A ⊆ T) (hb : B ⊆ T) : patch S A B ⊆ T := by
  intro i hi; rcases patch_mem.mp hi with h|h
  · exact ha h.1
  exact hb h.1

variable (p)
theorem patch_draw (T S : World d) (f : World d → ℝ) :
    draw T p f = draw T p (fun A => draw T p (fun B => f (patch S A B))) := by
  have aux (A : World d) : draw T p (fun B => f (patch S A B)) =
      draw (T \ S) p (fun b => f (A ∩ S ∪ b)) := by
    have e := proj p (fun b => f (A ∩ S ∪ b)) (T \ S) T
    rw [inter_eq_right.mpr sdiff_subset] at e
    rw [← e]
    · apply draw_eq p
      intro B hb
      unfold patch
      rw [show B ∩ (T \ S) = B \ S by
        ext i;have := @hb i;simp only [mem_inter,mem_sdiff];tauto]
  simp only [aux]
  have eq := proj p (fun a => draw (T \ S) p (fun b => f (a ∪ b))) S T
  rw [eq,← apart_draw p f (disjoint_left.mpr (fun i hi hj =>
    (mem_sdiff.mp hj).2 (mem_inter.mp hi).2) : Disjoint (T ∩ S) (T \ S))]
  rw [show T ∩ S ∪ T \ S = T by ext;simp]

theorem resample (T : World d) (R : World d → World d)
    (hs : ∀ A ⊆ T, R A ⊆ T)
    (hh : ∀ A ⊆ T, ∀ B ⊆ T, (∀ x ∈ R A, x ∈ A ↔ x ∈ B) → R B = R A)
    (f : World d → ℝ) :
    draw T p f = draw T p (fun A => draw T p (fun B => f (patch (R A) A B))) := by
  let F (S A : World d) := if R A = S then f A else 0
  have he : draw T p f = ∑ S ∈ T.powerset, draw T p (F S) := by
    rw [← dsum];exact draw_eq p fun A ha => by simp [F,hs A ha]
  rw [he]
  conv_lhs =>
    enter [2,S]
    rw [patch_draw p T S (F S)]
  rw [← dsum]
  apply draw_eq p
  intro A ha
  rw [← dsum]
  apply draw_eq p
  intro B hb
  have iffS (S : World d) : R (patch S A B) = S ↔ R A = S := by
    constructor
    · intro h
      have e := hh _ (patch_sub (S:=S) ha hb) A ha (fun i hi => patch_on (h ▸ hi))
      exact e.trans h
    intro h
    subst S
    exact hh A ha _ (patch_sub ha hb) fun i hi => (patch_on hi).symm
  simp [F,iffS,hs A ha]

theorem prob_cube (h : S ⊆ T) : pr T p (fun a => S ⊆ a) = p.val^#S := by
  rw [← all_on p S,← fixed_part p _ h]
  intro a; simp

theorem prob_avoid (T S : World d) :
    pr T p (fun a => Disjoint a S) = (1-p.val)^#(T ∩ S) := by
  rw [← avoids p (inter_subset_left (s₁:=T) (s₂:=S))]
  apply pe
  intro a ha
  rw [disjoint_left,disjoint_left]
  exact ⟨fun h i hi hj => h hi (mem_inter.mp hj).2,fun h i hi hj => h hi (mem_inter.mpr ⟨ha hi,hj⟩)⟩

theorem union_b {P Q : World d → Prop} {T : World d} :
    pr T p (fun a => P a ∨ Q a) ≤ pr T p P + pr T p Q := by
  unfold pr; rw [← dadd]
  apply draw_mono p;intro a _
  by_cases h : P a <;> by_cases k : Q a <;> simp [h,k,mark]

end
end Shore
#print axioms Shore.resample

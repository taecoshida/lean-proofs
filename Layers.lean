module
public import Contact
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

def both (p q : unitInterval) : unitInterval :=
  ⟨p.val*q.val,mul_nonneg p.2.1 q.2.1,(mul_le_of_le_one_left q.2.1 p.2.2).trans q.2.2⟩
theorem common (p q : unitInterval) (T : World d) (f : World d → ℝ) :
    draw T (both p q) f = draw T p (fun A => draw T q (fun B => f (A ∩ B))) := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp
  | insert i T hi ih =>
    have aux (g : World d → World d → ℝ)
        (hg : ∀ A ⊆ T, ∀ B ⊆ T, g A B = f (A ∩ B)) :
        draw T p (fun A => draw T q (g A)) = draw T (both p q) f := by
      rw [ih]; exact draw_eq p fun _ h => draw_eq q (hg _ h)
    have a := aux (fun A B => f (A ∩ insert i B)) (by
      intro A ha B _
      have h : i ∉ A := fun h => hi (ha h)
      simp [inter_insert_of_notMem h])
    have b := aux (fun A B => f (insert i A ∩ B)) (by
      intro A _ B hb
      have h : i ∉ B := fun h => hi (hb h)
      simp [insert_inter_of_notMem h])
    rw [step _ _ hi,step p _ hi]
    simp only [step q _ hi,dadd,dmul,← insert_inter_distrib]
    rw [a,b,← ih,← ih (fun A => f (insert i A))]
    simp only [both]
    ring

def unitDir (j : Fin d × Bool) : Site d := Pi.single j.1 (if j.2 then 1 else -1)
def spread (D : Finset (Fin d × Bool)) (A T : World d) :=
  (D.biUnion fun i => A.image (fun x => x + unitDir i)) ∩ T

theorem all_spread (A T : World d) : spread univ A T = nearSet A ∩ T := by
  ext x
  simp only [spread,mem_inter,mem_biUnion,mem_univ,true_and,mem_image,adjacent,nbr,Set.mem_range,unitDir]
  constructor
  · rintro ⟨⟨i,y,hy,h⟩,ht⟩;exact ⟨⟨y,hy,i,h⟩,ht⟩
  rintro ⟨⟨y,hy,i,h⟩,ht⟩;exact ⟨⟨i,y,hy,h⟩,ht⟩

def joined (q : unitInterval) : ℕ → unitInterval
| 0 => 0
| n+1 => mix (joined q n) q
def together (q : unitInterval) : ℕ → unitInterval
| 0 => 1
| n+1 => both (together q n) q

theorem moved_draw (q : unitInterval) (f : World d → ℝ) (x : Site d) (T : World d) :
    draw T q (fun A => f (A.image (·+x))) = draw (T.image (·+x)) q f := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp
  | insert i T hi ih =>
    rw [image_insert,step q _ hi,step q _ (by simpa using hi)]
    simp only [image_insert]
    rw [ih,ih (fun A => f (insert (i+x) A))]

theorem move_less (q : unitInterval) (f : World d → ℝ) (x : Site d) (T : World d)
    (hf : Monotone f) :
    draw T q (fun A => f (A.image (·+x) ∩ T)) ≤ draw T q f := by
  rw [moved_draw q (fun A => f (A ∩ T)),proj,inter_comm,← proj]
  exact draw_mono q fun _ _ => hf inter_subset_left

theorem dominate (q : unitInterval) (T : World d) (D : Finset (Fin d × Bool))
    (f : World d → ℝ) (hf : Monotone f) :
    draw T (together q #D) (fun A => f (spread D A T)) ≤ draw T (joined q #D) f := by
  induction D using Finset.induction_on generalizing f with
  | empty =>
    simp [spread]
    exact lower fun _ _ => hf (empty_subset _)
  | insert i D hi ih =>
    rw [card_insert_of_notMem hi,together,joined,common,merged]
    have h (A B : World d) : spread (insert i D) (A ∩ B) T ⊆
        spread D A T ∪ (B.image (·+unitDir i) ∩ T) := by
      intro j hj
      simp only [spread,mem_inter,mem_biUnion,mem_insert,mem_image,mem_union] at hj ⊢
      obtain ⟨⟨k,hk,a,⟨ha,hb⟩,rfl⟩,ht⟩ := hj
      rcases hk with rfl|hk
      · exact Or.inr ⟨⟨_,hb,rfl⟩,ht⟩
      exact Or.inl ⟨⟨_,hk,_,ha,rfl⟩,ht⟩
    let g := fun A => draw T q (fun B => f (A ∪ B))
    have hg : Monotone g :=
      fun _ _ h => draw_mono q (fun _ _ => hf (union_subset_union h (Subset.refl _)))
    refine le_trans ?_ (ih g hg)
    apply draw_mono
    intro A _
    exact (draw_mono q fun B _ => hf (h A B)).trans
      (move_less q (fun B => f (spread D A T ∪ B)) (unitDir i) T
        fun _ _ he => hf (union_subset_union (Subset.refl _) he))

end
end Shore
#print axioms Shore.dominate

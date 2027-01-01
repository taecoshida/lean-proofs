module
public import Layers
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

def sea (T V W F : World d) := reach (F \ W) (T \ V)
def coast (T V W F : World d) := (sea T V W F \ W) ∩ nearSet W
def thick (T V W : World d) (t : ℕ) (F : World d) :=
  mark (t ≤ #(coast T V W F))

theorem thick_mono (T V W : World d) (t : ℕ) : Monotone (thick T V W t) :=
  fun _ _ h => mark_le fun h' => h'.trans (tally_le
    (grow (sdiff_subset_sdiff h (Subset.refl _)) (Subset.refl _)))

def budget (d : ℕ) (p q : unitInterval) := mix p (mix (joined q (d*2)) (together q (d*2)))
theorem real_coast (hv : W ⊆ V) (T : World d) (p q : unitInterval) (t : ℕ) :
    odds T W (V \ W) ∅ p (together q (d*2)) t ≤
    draw T (budget d p q) (thick T V W t) := by
  have he : rest T W (V \ W) = T \ V := by
    ext i; have h := @hv i; simp only [resting,mem_sdiff];tauto
  unfold budget
  rw [merged]
  apply draw_mono p
  intro A _
  rw [merged]
  let g := fun H => draw T (together q (d*2)) fun Z => thick T V W t (A ∪ (H ∪ Z))
  have hg : Monotone g := fun _ _ h => draw_mono _ fun _ _ =>
    thick_mono _ _ _ _ (union_subset_union (Subset.refl _) (union_subset_union h (Subset.refl _)))
  have h := dominate q T univ g hg
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,all_spread] at h
  refine le_trans ?_ h
  apply draw_mono
  intro H _
  apply draw_mono
  intro Z _
  apply mark_le
  intro ht
  unfold front at ht
  rw [he] at ht
  refine ht.trans (tally_le (grow ?_ (Subset.refl _)))
  intro i hi
  simp only [flags,mem_union,mem_inter,mem_sdiff,adjacent] at hi ⊢
  rcases hi with ⟨ha,_,hn⟩|⟨h1,hit,hn⟩
  · exact ⟨Or.inl ha,hn⟩
  rcases h1 with ⟨y,⟨hy,_⟩,hm⟩|hz
  · exact ⟨Or.inr (Or.inl ⟨⟨y,hy,hm⟩,hit⟩),hn⟩
  exact ⟨Or.inr (Or.inr hz.1),hn⟩

def largeRoom (T V : World d) (r : ℕ) :=
  padded (padded V (r+1)) (r+2) ⊆ T

theorem access (hd : 2 ≤ d) (hp : p.val < 1) (ht : 0 < theta d p)
    (hq : 0 < q.val) {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) :
    ∃ r L : ℕ, 1 ≤ L ∧ ∀ (T V W : World d) (n : ℕ), 1 ≤ n → (L*n)^d ≤ #W →
      W ⊆ V → largeRoom T V r →
      b^(n^(d-1)) ≤ draw T (budget d p q) (thick T V W (n^(d-1))) := by
  have ha (m) : 0 < (together q m).val := by
    induction m with
    | zero => exact one_pos
    | succ m ih => exact mul_pos ih hq
  obtain ⟨r,L,hL,h⟩ := many_contacts hd hp ht (ha (d*2)) hb hb'
  refine ⟨r,L,hL,fun T V W n hn hw hv hu => le_trans (h T W (V \ W) n hn hw ?_)
    (real_coast hv T p q _)⟩
  have hh : V ⊆ T := pad_self.trans (pad_self.trans hu)
  exact ⟨hv.trans hh,sdiff_subset_sdiff hh (Subset.refl _),padded V (r+1),
    hv.trans pad_self,padded_mono sdiff_subset,hu⟩

theorem room_edge (h : largeRoom T V r) : nearSet V ⊆ T := by
  intro i hi
  obtain ⟨j,hj,he⟩ := adjacent.mp hi
  exact h (mem_biUnion.mpr ⟨j,pad_self hj,box_mem.mpr
    (fun k => (near_step he k).trans (by omega))⟩)

end
end Shore
#print axioms Shore.access

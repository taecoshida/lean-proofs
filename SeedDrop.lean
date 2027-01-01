module
public import SeedArms
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Seeds
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p u : unitInterval}
open Density

theorem drop_if_fork (hx : inside x 0 r) (hs : s ≤ r) (ht : 2*r ≤ t) (ht' : t+1 ≤ 3*r)
    (he : fork x s r η) (hm : clip η 0 (t+1) ≤ ξ) (hg : ∀ y, inside y x s → ξ y = true) :
    #(labels (wind d t) ξ) < #(labels (wind d t) (clip η 0 (t+1))) := by
  obtain ⟨a,ha,hea,b,hb,heb,hno⟩ := he
  obtain ⟨v,hv,hva⟩ := reaches_edge hx ha hs ht ht' hea
  obtain ⟨w,hw,hwb⟩ := reaches_edge hx hb hs ht ht' heb
  have inc {i : Site d} (h : clip η 0 (t+1) i = true) : ξ i = true :=
    le_antisymm (by cases ξ i <;> decide) (h ▸ hm i)
  refine loses_label hm hv hw (first_open (back hva)) (first_open (back hwb)) ?_
    (splice (back (enlarge (fun _ => inc) a hva)) (splice (connect_full ha hb hg)
      (enlarge (fun _ => inc) b hwb)))
  intro hwv
  apply hno
  refine enlarge (η:=clip η 0 (t+1)) ?_ a (splice hva (splice hwv (back hwb)))
  intro i hi
  obtain ⟨hi,hg⟩ := clip_inside hi
  simp only [clip,ite_eq_left (concat hi (Links.flip hx) (show t+1+r ≤ 4*r by omega)),hg]

def nodes (d t : ℕ) := box (0 : Site d) (t+1)
def count (d t : ℕ) := #(nodes d t)

def enumBox (d t : ℕ) : Fin (count d t) ↪ Site d :=
  (nodes d t).equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem enum_eq (i : Site d) (h : i ∈ nodes d t) :
    enumBox d t ((nodes d t).equivFin ⟨i,h⟩) = i :=
  congrArg Subtype.val ((nodes d t).equivFin.symm_apply_apply ⟨i,h⟩)

def sheet (a : Bits (count d t)) (i : Site d) :=
  if h : i ∈ nodes d t then a ((nodes d t).equivFin ⟨i,h⟩) else false

theorem recover (t : ℕ) (η : Config d) :
    sheet (t:=t) (sample (enumBox d t) η) = clip η 0 (t+1) := by
  funext i
  by_cases h : i ∈ nodes d t
  · rw [sheet,dite_eq_left h,clip,ite_eq_left (box_mem.mp h)]
    exact congrArg η (enum_eq i h)
  have h' : ¬inside i 0 (t+1) := fun hi => h (box_mem.mpr hi)
  simp [clip,h',sheet,h]

def score (d t : ℕ) (a : Bits (count d t)) : ℝ := #(labels (wind d t) (sheet a))

theorem sheet_mono (d t : ℕ) : Monotone (@sheet d t) := by
  intro a b h i
  simp only [sheet]
  split
  · apply h
  exact le_rfl

theorem score_anti (d t : ℕ) : Antitone (score d t) := by
  intro a b h
  exact (show (#(labels (wind d t) (sheet b)) : ℝ) ≤
    #(labels (wind d t) (sheet a)) from Nat.cast_le.mpr
      (card_le_card (labels_anti _ (sheet_mono d t h))))

def sites (t : ℕ) (x : Site d) (s : ℕ) :=
  univ.filter (fun i => inside (enumBox d t i) x s)

theorem score_fall (hx : inside x 0 r) (hs : s ≤ r) (ht : 2*r ≤ t) (ht' : t+1 ≤ 3*r)
    (η : Config d) :
    mark (fork x s r η) ≤ changeBy (score d t) (sites t x s) (sample (enumBox d t) η) := by
  let a := sample (enumBox d t) η
  let V := sites t x s
  by_cases he : fork x s r η
  · rw [mark,ite_eq_left he]
    have ha : clip η 0 (t+1) ≤ sheet (d:=d) (t:=t) (fill V a) := by
      rw [← recover]
      apply sheet_mono d t
      intro i
      simp only [fill]
      split
      · simp
      exact le_rfl
    have hg (y : Site d) (hy : inside y x s) : sheet (d:=d) (t:=t) (fill V a) y = true := by
      have hi : y ∈ nodes d t := box_mem.mpr (concat hy hx (by omega))
      have hj : (nodes d t).equivFin ⟨y,hi⟩ ∈ V := by
        exact mem_filter.mpr ⟨mem_univ _,by rw [enum_eq];exact hy⟩
      rw [sheet,dite_eq_left hi]
      exact ite_eq_left hj
    have H := drop_if_fork hx hs ht ht' he ha hg
    simp only [changeBy,score,recover]
    rw [le_sub_iff_add_le',← Nat.cast_one (R:=ℝ),← Nat.cast_add]
    exact Nat.cast_le.mpr H
  rw [mark,ite_eq_right he]
  exact change_pos (score_anti _ _) _ _

end
end Seeds
#print axioms Seeds.drop_if_fork
#print axioms Seeds.score_fall

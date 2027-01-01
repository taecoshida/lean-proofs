module

public import Geometry

@[expose] public section

/-!
Integral comparison for the exact signed chain presentation of the paper.
At every sufficiently small scale, the ordered Vietoris complex has the same
homology. The comparison also controls the maps between different scales.
-/
namespace VertexCounting
noncomputable section
open VChain VChain.Frame Finset
variable {n : ℕ} {X : OnVertices n} {r s : ℝ}

abbrev near (X : OnVertices n) (r : ℝ) := fine (Set.univ : Set (points X)) r
abbrev VH (X : OnVertices n) (r : ℝ) (k : ℕ) := (tuples (points X)).Hom (near X r) k
abbrev SH (X : OnVertices n) (k : ℕ) := (simplex (Fin n)).Hom X.val k

theorem has_empty (hn : 0 < n) (X : OnVertices n) : ∅ ∈ X.val := by
  let v : Fin n := ⟨0,hn⟩
  exact X.property.1 _ (X.property.2 v) _ (empty_subset _)

theorem princ_down (F : Finset (Fin n)) : (simplex (Fin n)).Down (principal F) :=
  fun _ _ h e => Finset.Subset.trans e h

theorem princ_le {F : Finset (Fin n)} (h : F ∈ X.val) : principal F ⊆ X.val :=
  fun G e => X.property.1 F h G e

theorem princ_cone {F : Finset (Fin n)} (hn : F.card ≠ 0) :
    ∃ v, ∀ G ∈ principal F, insert v G ∈ principal F := by
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  exact ⟨v,fun _ e => insert_subset hv e⟩

theorem principal_carrier (X : OnVertices n) :
    (simplex (Fin n)).Carrier X.val (simplex (Fin n)) X.val principal where
  down := fun i j h e => X.property.1 i h j e
  mono := fun _ _ _ e _ h => Finset.Subset.trans h e
  target := fun _ h => princ_le h
  aug := fun _ _ => empty_subset _
  fill := by
    intro F _ hn
    obtain ⟨v,hv⟩ := princ_cone hn
    exact simplex_fills v hv

def aboveFace (X : OnVertices n) (r : ℝ) (F : Finset (Fin n)) :=
  fine (region X (principal F)) r

theorem over_carrier (X : OnVertices n) (hr : 0 < r) :
    (simplex (Fin n)).Carrier X.val (tuples (points X)) (near X r) (aboveFace X r) where
  down := (principal_carrier X).down
  mono := fun _ _ hi e => fine_sub (fun _ h => (principal_carrier X).mono hi e h) le_rfl
  target := fun _ _ => fine_sub (Set.subset_univ _) le_rfl
  aug := fun _ _ => fine_nil _ _
  fill := by
    intro F h hn
    obtain ⟨v,hv⟩ := princ_cone hn
    exact region_fills hr (princ_le h) (princ_down F) (empty_subset _) v hv

theorem hull_carrier (h0 : ∅ ∈ X.val) (hr : GoodScale X r) :
    (tuples (points X)).Carrier (near X r) (simplex (Fin n)) X.val (hull X) where
  down := fine_down _ _
  mono := fun _ _ _ e => hull_mono e
  target := fun l _ => hull_le h0 l
  aug := fun _ _ => .inl rfl
  fill := by
    intro l hl hn
    obtain ⟨v,hv⟩ := hr.2 l hl hn
    exact simplex_fills v hv

def backOver (X : OnVertices n) (r : ℝ) (l : List (points X)) :=
  fine (region X (hull X l)) r

theorem back_carrier (h0 : ∅ ∈ X.val) (hr : GoodScale X r) :
    (tuples (points X)).Carrier (near X r) (tuples (points X)) (near X r)
      (backOver X r) where
  down := fine_down _ _
  mono := fun _ _ _ e => fine_sub (fun _ h => hull_mono e h) le_rfl
  target := fun _ _ => fine_sub (Set.subset_univ _) le_rfl
  aug := fun _ _ => fine_nil _ _
  fill := by
    intro l hl hn
    obtain ⟨v,hv⟩ := hr.2 l hl hn
    exact region_fills hr.1 (hull_le h0 l) (hull_down l) (.inl rfl) v hv

theorem retract {f : (simplex (Fin n)).E →ₗ[ℤ] (tuples (points X)).E}
    {g : (tuples (points X)).E →ₗ[ℤ] (simplex (Fin n)).E}
    (hf : (simplex (Fin n)).MapOn X.val (tuples (points X)) (near X r) f)
    (cf : (simplex (Fin n)).Carried X.val (tuples (points X)) (aboveFace X r) f)
    (hg : (tuples (points X)).MapOn (near X r) (simplex (Fin n)) X.val g)
    (cg : (tuples (points X)).Carried (near X r) (simplex (Fin n)) (hull X) g)
    {k : ℕ} (z : SH X k) : hg.hom k (hf.hom k z) = z := by
  rw [← comp_hom]
  refine ((principal_carrier X).equal (hg.comp hf) (identity _ _) ?_ ?_ z).trans (id_hom z)
  · intro F hF
    apply cg.send (cf F hF) (fine_sub (Set.subset_univ _) le_rfl)
    intro l hl
    rintro G (rfl|⟨x,hx,e⟩)
    · exact empty_subset _
    · exact e.trans (hl.1 x hx)
  · exact fun _ _ => gen (Finset.Subset.refl _) rfl

theorem coretract (h0 : ∅ ∈ X.val) (hr : GoodScale X r)
    {f : (simplex (Fin n)).E →ₗ[ℤ] (tuples (points X)).E}
    {g : (tuples (points X)).E →ₗ[ℤ] (simplex (Fin n)).E}
    (hf : (simplex (Fin n)).MapOn X.val (tuples (points X)) (near X r) f)
    (cf : (simplex (Fin n)).Carried X.val (tuples (points X)) (aboveFace X r) f)
    (hg : (tuples (points X)).MapOn (near X r) (simplex (Fin n)) X.val g)
    (cg : (tuples (points X)).Carried (near X r) (simplex (Fin n)) (hull X) g)
    {k : ℕ} (z : VH X r k) : hf.hom k (hg.hom k z) = z := by
  rw [← comp_hom]
  refine ((back_carrier h0 hr).equal (hf.comp hg) (identity _ _) ?_ ?_ z).trans (id_hom z)
  · intro l hl
    apply cf.send (cg l hl) (hull_le h0 l)
    intro F hF
    exact fine_sub (fun _ h => hull_down l hF h) le_rfl
  · intro l hl
    exact gen ⟨fun x hx => .inr ⟨x,hx,Finset.Subset.refl _⟩,hl.2⟩ rfl

theorem vietoris_comparison (h0 : ∅ ∈ X.val) (hr : GoodScale X r) (k : ℕ) :
    Nonempty (SH X k ≃ₗ[ℤ] VH X r k) := by
  obtain ⟨f,hf,cf⟩ := (over_carrier X hr.1).lift
  obtain ⟨g,hg,cg⟩ := (hull_carrier h0 hr).lift
  exact ⟨LinearEquiv.ofLinearMap (hf.hom k) (hg.hom k)
    (LinearMap.ext (coretract h0 hr hf cf hg cg)) (LinearMap.ext (retract hf cf hg cg))⟩

theorem change_scale (X : OnVertices n) (hs : s ≤ r) :
    (tuples (points X)).MapOn (near X s) (tuples (points X)) (near X r) LinearMap.id :=
  ⟨fun _ h => gen (fine_sub Set.Subset.rfl hs h) rfl,fun _ _ => rfl,rfl⟩

theorem finer_injective (h0 : ∅ ∈ X.val) (hr : GoodScale X r) (hs : 0 < s) (e : s ≤ r)
    (k : ℕ) : Function.Injective ((change_scale X e).hom k) := by
  obtain ⟨f,hf,cf⟩ := (over_carrier X hs).lift
  obtain ⟨g,hg,cg⟩ := (hull_carrier h0 hr).lift
  have car : (tuples (points X)).Carried (near X s) (simplex (Fin n)) (hull X)
      (g.comp LinearMap.id) := fun l hl => cg l (fine_sub Set.Subset.rfl e hl)
  have hi := coretract h0 (hr.smaller hs e) hf cf (hg.comp (change_scale X e)) car (k := k)
  intro x y h
  rw [← hi x,← hi y,comp_hom hg (change_scale X e),comp_hom hg (change_scale X e),h]

end
end VertexCounting
#print axioms VertexCounting.vietoris_comparison
#print axioms VertexCounting.finer_injective

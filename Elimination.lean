module
public import Orientation
public import Decoder
public import Presented
@[expose] public section

/-! Eliminate every copied edge and keep the selected integral columns. -/
open Finset HomotopyTypes
namespace Triangular.Net
noncomputable section
variable {n k b : ℕ} {X : Type} [AddCommGroup X] {D : Net X b}

theorem presentation (h : D.below n) (S : Set Edge) :
    Presented (D.live n k S) (D.rels n k) (D.label n k S) := by
  classical
  refine ⟨⟨D.zero_off S,?_⟩,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    have h₀ := valid3 h ht
    apply (orientation _ (no_pad (D.zero_off S)) h₀).mpr
    simp only [law]
    rw [decode h (show sorted n (t.1,t.2.2) from ⟨h₀.1.trans h₀.2.1,h₀.2.2⟩),
        decode h (show sorted n (t.1,t.2.1) from ⟨h₀.1,h₀.2.1.trans h₀.2.2⟩),
        decode h (show sorted n (t.2.1,t.2.2) from h₀.2),← map_add]
    exact congrArg _ (D.ok.2 _ ht)
  · intro H _ g hg
    let u := fun p => if sorted n p then g (edge n k p) else 0
    have hu : good D.R D.T u := by
      constructor
      · intro p hp
        unfold u
        split_ifs with he
        · exact hg.1 _ (fun hf => hp ((alive h he).mp hf).1)
        · rfl
      intro t ht
      have h₀ := valid3 h ht
      have hh := (orientation g (no_pad hg.1) h₀).mp (hg.2 _ ⟨t,ht,rfl⟩)
      unfold law u
      rw [ite_eq_left (show sorted n (t.1,t.2.2) from ⟨h₀.1.trans h₀.2.1,h₀.2.2⟩),
          ite_eq_left (show sorted n (t.1,t.2.1) from ⟨h₀.1,h₀.2.1.trans h₀.2.2⟩),
          ite_eq_left (show sorted n (t.2.1,t.2.2) from h₀.2)]
      exact hh
    obtain ⟨L,hL⟩ := D.lift H u hu
    have hv (p) (hp : p ∈ D.R) : L (D.w p) = g (edge n k p) :=
      (hL p hp).trans (ite_eq_left (valid h hp))
    have le : D.cut S ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p,hp,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker]
      by_cases hh : p ∈ D.R
      · rw [hv p hh]
        exact hg.1 _ (fun hf => ((alive h (valid h hh)).mp hf).2 hp)
      rw [D.ok.1 _ hh,map_zero]
    refine ⟨(D.cut S).liftQ L le,?_⟩
    rintro _ ⟨p,⟨hp,_⟩,rfl⟩
    rw [decode h (valid h hp)]
    exact hv _ hp
  · intro H _ f g he
    have eq : f.comp (D.cut S).mkQ = g.comp (D.cut S).mkQ := by
      apply D.unique
      intro p hp
      rw [LinearMap.comp_apply,LinearMap.comp_apply,← decode (k:=k) h (valid h hp)]
      by_cases hs : p ∈ S
      · rw [D.zero_off S _ (fun hh => ((alive h (valid h hp)).mp hh).2 hs),map_zero,map_zero]
      exact he _ ⟨p,⟨hp,hs⟩,rfl⟩
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := (D.cut S).mkQ_surjective x
    exact LinearMap.congr_fun eq z

def space (D : Net X b) (n k : ℕ) (S : Set Edge) :=
  complexOf (k+2) (D.live n k S) (D.rels n k)

theorem homology (h : D.below n) (S : Set Edge) :
    Nonempty (Homology (D.space n k S) (k+2) ≃+ (X ⧸ D.cut S)) :=
  computed (rels_spec h) (live_spec h) _ (presentation h S)

theorem tree (h : D.below n) (hn : 2 ≤ n) (S : Set Edge) (hs : S ⊆ D.R)
    (hc : S.ncard = b) [Finite (X ⧸ D.cut S)] :
    RealizesTree (k+2) (D.space n k S) (X ⧸ D.cut S) := by
  refine is_tree (rels_spec h) (live_spec h) _ (presentation h S) (by omega)
    (by rw [Fintype.card_fin];omega) ?_
  have hi : Set.InjOn (edge n k) ((D.R : Set Edge) \ S) :=
    fun _ hp _ hq he => edge_inj (valid h hp.1) (valid h hq.1) he
  have hi' : (D.rels n k).ncard ≤ D.T.card :=
    (Set.ncard_image_le (f:=tri n k) (s:=(D.T : Set Tri))).trans (Set.ncard_coe_finset _).le
  have eq := Set.ncard_sdiff_add_ncard_of_subset hs
  rw [hc,Set.ncard_coe_finset] at eq
  rw [live,hi.ncard_image]
  have := D.balance
  omega
end
end Triangular.Net
#print axioms Triangular.Net.homology
#print axioms Triangular.Net.tree

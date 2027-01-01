module
public import Geodesics
@[expose] public section

/-! Distances between transversals. The family can consist of any
complexes with the stated top faces and a common full skeleton. -/
open Finset
open scoped Classical
namespace Layers
noncomputable section
variable {I : Type} [Fintype I]
def different (u v : I → Bool) := univ.filter (fun i => u i ≠ v i)

theorem bit_walk (u v : I → Bool) :
    ∃ w : ℕ → I → Bool, w 0 = u ∧ w (different u v).card = v ∧
      ∀ i, i < (different u v).card → (different (w i) (w (i+1))).card = 1 := by
  generalize he : (different u v).card = m
  induction m generalizing u with
  | zero =>
    have hh : u = v := by
      funext i
      by_contra hn
      have hpos : 0 < (different u v).card := card_pos.mpr
        ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
      omega
    exact ⟨fun _ => u,rfl,hh,fun _ h => by omega⟩
  | succ m ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (different u v).card by omega)
    let u' := Function.update u i (v i)
    have hn : u i ≠ v i := (mem_filter.mp hi).2
    have he' : different u' v = (different u v).erase i := by
      ext j
      by_cases hj : j = i
      · subst j; simp [different,u']
      · simp [different,u',hj]
    have hc : (different u' v).card = m := by rw [he',card_erase_of_mem hi,he]; omega
    have hu : different u u' = {i} := by
      ext j
      by_cases hj : j = i
      · subst j; simp [different,u',hn]
      · simp [different,u',hj]
    obtain ⟨w,h0,h1,h2⟩ := ih u' hc
    let z : ℕ → I → Bool
      | 0 => u
      | k+1 => w k
    refine ⟨z,rfl,h1,?_⟩
    rintro (_|k) hk
    · change (different u (w 0)).card = 1
      rw [h0,hu,card_singleton]
    exact h2 k (by omega)

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ}
variable (Z : (I → Bool) → Set (Finset V)) (B : Finset (Finset V))
  (e : I → Bool → Finset V)
structure Cube (d : ℕ) : Prop where
  skel : ∀ u, full d (Z u)
  inject : ∀ i b j c, e i b = e j c → i = j ∧ b = c
  outside : ∀ i b, e i b ∉ B
  top : ∀ u, tops d (Z u) = B ∪ univ.image (fun i => e i (u i))

variable {Z B e}
theorem cube_extra (h : Cube Z B e d) (u v : I → Bool) :
    (extra d (Z u) (Z v)).card = (different u v).card := by
  have he : extra d (Z u) (Z v) = (different u v).image (fun i => e i (v i)) := by
    ext F
    rw [extra,h.top,h.top,mem_sdiff,mem_union,mem_union]
    constructor
    · rintro ⟨hb|ha,hn⟩
      · exact False.elim (hn (Or.inl hb))
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      intro hi
      exact hn (Or.inr (mem_image.mpr ⟨i,mem_univ _,congrArg (e i) hi⟩))
    · intro he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      refine ⟨Or.inr (mem_image_of_mem _ (mem_univ _)),?_⟩
      rintro (hb|ha)
      · exact h.outside i _ hb
      obtain ⟨j,_,hj⟩ := mem_image.mp ha
      obtain ⟨rfl,hij⟩ := h.inject _ _ _ _ hj
      exact (mem_filter.mp hi).2 hij
  rw [he,card_image_of_injective _ (fun _ _ hx => (h.inject _ _ _ _ hx).1)]

theorem cube_distance (h : Cube Z B e d) (u v : I → Bool) :
    (∃ w : ℕ → I → Bool, w 0 = u ∧ w (different u v).card = v ∧
      walk d (different u v).card (Z ∘ w)) ∧
    ∀ (m : ℕ) (Y : ℕ → Set (Finset V)), Y 0 = Z u → Y m = Z v → walk d m Y →
      (different u v).card ≤ m := by
  constructor
  · obtain ⟨w,h0,h1,hw⟩ := bit_walk u v
    refine ⟨w,h0,h1,fun _ _ => h.skel _,fun i hi => ?_⟩
    have he : different (w (i+1)) (w i) = different (w i) (w (i+1)) := by
      ext; simp [different,ne_comm]
    simp only [adjacent,Function.comp_apply,cube_extra h,he,hw i hi,and_self]
  · intro m Y h0 hm hw
    have he := walk_faces hw
    rwa [h0,hm,cube_extra h] at he
end
end Layers
#print axioms Layers.cube_distance

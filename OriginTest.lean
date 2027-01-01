module
public import BlockGap
@[expose] public section

open Finset Ordered Unpin PinnedSource Links MeasureTheory
open scoped Classical
namespace Renormalization
noncomputable section
variable {d t r j n : ℕ} {x y z : Site d} {η ξ : Config d}

open BoxTransfer ProbabilityTheory
theorem visible {s : ℕ} (hy : inside y x s) (hs : s+2*r ≤ t)
    (h : ∀ z, inside z x t → η z = ξ z) (hg : large η y r) : large ξ y r := by
  refine bigger ?_ (large_clip η y (selfIn y r) hg) le_rfl
  intro z hz
  obtain ⟨hz,he⟩ := clip_inside hz
  exact (h z (concat hz hy (by omega))).symm.trans he

def acceptable (x : Site d) (r : ℕ) (η : Config d) :=
  ¬absent x r η ∧ ¬separated x (4*r) η

theorem local_acceptable (h : ∀ z, inside z x (16*r) → η z = ξ z) :
    acceptable x r η ↔ acceptable x r ξ := by
  have inv {s k : ℕ} {z : Site d} (hz : inside z x s) (hs : s+2*k ≤ 16*r) :
      large η z k ↔ large ξ z k :=
    ⟨visible hz hs h,visible hz hs (fun w hw => (h w hw).symm)⟩
  have eq : clip η x (2*(4*r)) = clip ξ x (2*(4*r)) := by
    funext z
    unfold clip
    split
    next hz => exact h z fun i => (hz i).trans (by omega)
    rfl
  unfold acceptable absent separated
  rw [eq]
  refine and_congr (not_congr (not_congr (exists_congr fun y =>
    and_congr_right fun hy => inv hy (by omega)))) (not_congr (exists_congr fun y =>
    and_congr_right fun hy => and_congr (inv hy (by omega)) (exists_congr fun z =>
    and_congr_right fun hz => and_congr (inv hz (by omega)) Iff.rfl)))

def ordinaryBlock (d : ℕ) (hr : 2 ≤ r) : Block d (16*r) where
  pick u ω := (scheme d).site u (32*r) ω
  good u := acceptable u r
  near u ω i := ((scheme d).close u (32*r) ω i).trans (by omega)
  read u ω ν h := (scheme d).localize u (32*r) ω ν
    fun z hz => h z fun i => (hz i).trans (by omega)
  localGood _ _ _ := local_acceptable
  join u v ω hv hu hv' := by
    have ha : 32*r/32 = r := by omega
    have he : wide (32*r) (32*r) = 4*r := by simp [wide,ha]
    have H := combine (η:=ω) (j:=32*r) (a:=32*r) (b:=32*r) (by omega) hv
      le_rfl (by omega) le_rfl (by omega) (ha.symm ▸ hu.1) (ha.symm ▸ hv'.1)
      (he.symm ▸ hu.2)
    unfold joint trim at H
    rw [show 32*r/2 = 16*r by omega] at H
    exact H

theorem move_large (a : Site d) (h : ∀ z, ξ (z+a) = η z) (hg : large η x r) :
    large ξ (x+a) r := by
  obtain ⟨u,⟨k,hk⟩,v,⟨l,hl⟩,he⟩ := hg
  exact ⟨u+a,⟨_,walk_shift η ξ a h _ _ _ hk⟩,v+a,⟨_,walk_shift η ξ a h _ _ _ hl⟩,
    by simpa only [add_sub_add_right_eq_sub]⟩

theorem move_in (a : Site d) (h : inside y x t) : inside (y+a) (x+a) t :=
  fun i => by simpa only [Pi.add_apply,add_sub_add_right_eq_sub] using h i

theorem move_ok (a : Site d) (h : ∀ z, ξ (z+a) = η z) (ho : acceptable x r η) :
    acceptable (x+a) r ξ := by
  have hi (z : Site d) : η (z + -a) = ξ z := by simpa using (h (z + -a)).symm
  refine ⟨?_,?_⟩
  · obtain ⟨y,hy,hg⟩ := not_not.mp ho.1
    exact not_not.mpr ⟨_,move_in a hy,move_large a h hg⟩
  rintro ⟨u,hu,hgu,v,hv,hgv,hn⟩
  apply ho.2
  refine ⟨u + -a,by simpa using move_in (-a) hu,move_large (-a) hi hgu,
    v + -a,by simpa using move_in (-a) hv,move_large (-a) hi hgv,?_⟩
  rintro ⟨k,hk⟩
  have hc (z : Site d) :
      clip ξ (x+a) (2*(4*r)) (z+a) = clip η x (2*(4*r)) z := by
    by_cases he : inside z x (2*(4*r))
    · simp [clip,he,move_in a he,h]
    have he' : ¬inside (z+a) (x+a) (2*(4*r)) := fun hn => he (by simpa using move_in (-a) hn)
    simp [clip,he,he']
  exact hn ⟨k,by simpa using walk_shift _ _ a hc _ _ k hk⟩

variable (p : unitInterval)

def origin (d r : ℕ) := {ω : Config d | ¬acceptable 0 r ω}

theorem stationary (x : Site d) (r : ℕ) :
    (law d p).real {η | ¬acceptable x r η} = (law d p).real (origin d r) := by
  let e := Equiv.addRight (-x)
  let u := MeasurableEquiv.piCongrLeft (fun _ : Site d => Bool) e
  have hm : MeasurePreserving u (law d p) (law d p) :=
    ⟨u.measurable,Measure.infinitePi_map_piCongrLeft
      (fun _ : Site d => bernoulliMeasure true false p) e⟩
  have he : {η | ¬acceptable x r η} = u ⁻¹' origin d r := by
    ext η
    have h (z : Site d) : u η (z + -x) = η z := by
      change (MeasurableEquiv.piCongrLeft (fun _ : Site d => Bool) e) η (e z) = _
      rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
    apply not_congr
    constructor
    · intro g; simpa using move_ok (-x) h g
    intro g
    simpa using move_ok (η:=u η) (ξ:=η) x (fun z => by simpa using (h (z+x)).symm) g
  rw [he,Measure.real,Measure.real,hm.measure_preimage_emb u.measurableEmbedding]

#print axioms stationary
#print axioms ordinaryBlock
end
end Renormalization

module
public import SeedDrop
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Seeds
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p u : unitInterval}
open Density ProbabilityTheory

theorem translated (a : Site d) (h : ∀ v, ξ (v+a) = η v) :
    z ∈ cluster (clip η x t) y ↔ z+a ∈ cluster (clip ξ (x+a) t) (y+a) := by
  have he (v : Site d) : clip ξ (x+a) t (v+a) = clip η x t v := by
    have ei : inside (v+a) (x+a) t ↔ inside v x t :=
      ⟨fun hv => by simpa using move_in (-a) hv,move_in a⟩
    simp only [clip,ei,h]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,walk_shift _ _ a he _ _ _ hk⟩
  rintro ⟨k,hk⟩
  have hg (v : Site d) : clip η x t (v + -a) = clip ξ (x+a) t v := by
    simpa using (he (v + -a)).symm
  exact ⟨k,by simpa using walk_shift _ _ (-a) hg _ _ _ hk⟩

theorem shift_fork (a : Site d) (h : ∀ v, ξ (v+a) = η v)
    (he : fork x s r η) : fork (x+a) s r ξ := by
  have go {y} (hy : through η x r y) : through ξ (x+a) r (y+a) := by
    obtain ⟨v,hv,hn⟩ := hy
    exact ⟨_,(translated a h).mp hv,fun h' => hn (by simpa using move_in (-a) h')⟩
  obtain ⟨b,hb,hb',c,hc,hc',hn⟩ := he
  exact ⟨_,move_in a hb,go hb',_,move_in a hc,go hc',fun h' => hn ((translated a h).mpr h')⟩

def risk (d : ℕ) (p : unitInterval) (s r : ℕ) :=
  (law d p).real {η | fork 0 s r η}

theorem same (p : unitInterval) (P : Site d → Config d → Prop)
    (hp : ∀ {x η ξ} (a : Site d), (∀ v, ξ (v+a) = η v) → P x η → P (x+a) ξ)
    (x : Site d) : (law d p).real {η | P x η} = (law d p).real {η | P 0 η} := by
  let e := Equiv.addRight (-x)
  let u := MeasurableEquiv.piCongrLeft (fun _ : Site d => Bool) e
  have hm : MeasurePreserving u (law d p) (law d p) :=
    ⟨u.measurable,Measure.infinitePi_map_piCongrLeft (fun _ : Site d => bernoulliMeasure true false p) e⟩
  have he : {η | P x η} = u ⁻¹' {η | P 0 η} := by
    ext η
    have h (z : Site d) : u η (z + -x) = η z := by
      change (MeasurableEquiv.piCongrLeft (fun _ : Site d => Bool) e) η (e z) = _
      rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
    change P x η ↔ P 0 (u η)
    constructor
    · intro g; simpa using hp (-x) h g
    intro g
    have h' (z : Site d) : η (z+x) = u η z := by simpa using (h (z+x)).symm
    simpa using hp x h' g
  rw [he,Measure.real,Measure.real,hm.measure_preimage_emb u.measurableEmbedding]

theorem risk_eq (p : unitInterval) (x : Site d) (s r : ℕ) :
    (law d p).real {η | fork x s r η} = risk d p s r :=
  same p (fun x => fork x s r) (fun _ h => shift_fork _ h) x

def loadSize (d s : ℕ) := (2*s+1)^d

theorem risk_bound (p : unitInterval) (hx : inside x 0 r) (hs : s ≤ r)
    (ht : 2*r ≤ t) (ht' : t+1 ≤ 3*r) :
    (p:ℝ)^loadSize d s * risk d p s r ≤
      ∑ i ∈ sites t x s, charge p (score d t) i := by
  let g := changeBy (score d t) (sites t x s)
  have h : risk d p s r ≤ mu p g := by
    have hm : Measurable (fork x s r) := observable _ (fun _ _ h => fork_local h)
    rw [← risk_eq p x,← (prob_mark p hm).2,mu,← average p (enumBox d t) g]
    exact integral_mono (prob_mark p hm).1 (BoxTransfer.integrable p _ _) (score_fall hx hs ht ht')
  have hc : #(sites t x s) ≤ loadSize d s :=
    capacity (x:=x) (enumBox d t) fun _ hi => (mem_filter.mp hi).2
  refine le_trans ?_ (block_derivative p _ (score_anti d t) (sites t x s))
  exact mul_le_mul (pow_le_pow_of_le_one p.2.1 p.2.2 hc) h measureReal_nonneg (pow_nonneg p.2.1 _)

end
end Seeds
#print axioms Seeds.risk_bound

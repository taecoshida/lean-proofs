module
public import Many
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

open Seeds
variable (k : ℕ)
def wide_spanAt (x : Site d) (s r : ℕ) (η : Config d) :=
  ∀ e : Site d, inside e 0 1 → e ≠ 0 →
    ∃ a, inside a x s ∧ ∃ b, inside b (x + embed (8*r) e) s ∧
        b ∈ cluster (clip η x (16*r+8*k*r)) a

theorem wide_span_local (h : ∀ z, inside z x (16*r+8*k*r) → η z = ξ z) :
    wide_spanAt k x s r η ↔ wide_spanAt k x s r ξ := by
  have he : clip η x (16*r+8*k*r) = clip ξ x (16*r+8*k*r) := by
    funext z
    unfold clip
    split
    next hi => exact h _ hi
    rfl
  unfold wide_spanAt
  rw [he]

theorem wide_span_increases (h : ∀ z, η z = true → ξ z = true)
    (hs : wide_spanAt k x s r η) : wide_spanAt k x s r ξ := by
  intro e he hn
  obtain ⟨a,ha,b,hb,hc⟩ := hs e he hn
  refine ⟨a,ha,b,hb,enlarge ?_ a hc⟩
  intro z hz
  obtain ⟨hi,ho⟩ := clip_inside hz
  simp [clip,hi,h z ho]

theorem wide_span_moves (a : Site d) (h : ∀ v, ξ (v+a) = η v)
    (hs : wide_spanAt k x s r η) : wide_spanAt k (x+a) s r ξ := by
  intro e he hn
  obtain ⟨b,hb,c,hc,hbc⟩ := hs e he hn
  refine ⟨_,move_in a hb,_,?_,(translated a h).mp hbc⟩
  rw [add_right_comm x]
  exact move_in a hc

def wide_missing (d : ℕ) (p : unitInterval) (s r : ℕ) :=
  (law d p).real {η | ¬wide_spanAt k 0 s r η}

theorem wide_missing_eq (p : unitInterval) (x : Site d) (s r : ℕ) :
    (law d p).real {η | ¬wide_spanAt k x s r η} = wide_missing k d p s r := by
  apply same p (fun x η => ¬wide_spanAt k x s r η) _ x
  intro z η ξ a h hf he
  have hh (v : Site d) : η (v + -a) = ξ v := by simpa using (h (v + -a)).symm
  exact hf (by simpa using wide_span_moves k (-a) hh he)

theorem wide_missing_le (d s r : ℕ) (h : (p:ℝ) ≤ u) : wide_missing k d u s r ≤ wide_missing k d p s r := by
  have hl := projectLaw (d:=d) p u h p low (lower_law p u h)
  have hh := projectLaw (d:=d) p u h u high (upper_law p u h)
  have hm : Measurable (wide_spanAt k (0 : Site d) s r) := observable _ fun _ _ h => wide_span_local k h
  have ha := measurableSet_setOfPred.mpr hm.not
  unfold wide_missing
  rw [← hl.measureReal_preimage ha.nullMeasurableSet,← hh.measureReal_preimage ha.nullMeasurableSet]
  have hle : ∀ i, low i = true → high i = true := by decide
  exact measureReal_mono (fun ω hω he => hω (wide_span_increases k
    (η:=projectBits low ω) (ξ:=projectBits high ω) (fun i => hle (ω i)) he))

theorem wide_chosen_long (hd : 2 ≤ d) (hr : 1 ≤ r) (hs : s ≤ r) (h : wide_spanAt k x s r η) :
    through η x r (chosen x s r η) := by
  let e : Site d := fun _ => 1
  have he : inside e 0 1 := by intro i; simp [e]
  have hn : e ≠ 0 := fun h' => by simpa [e] using congrFun h' ⟨0,by omega⟩
  obtain ⟨a,ha,b,hb,hc⟩ := h e he hn
  have hv : ∃ a, inside a x s ∧ through η x r a :=
    ⟨_,ha,route_through hr hs ha (remote hr hs he hn hb)
      (enlarge (fun _ hh => (clip_inside hh).2) _ hc)⟩
  rw [Seeds.chosen,dite_eq_left hv]
  exact hv.choose_spec.2

def wide_healthy (x : Site d) (s r : ℕ) (η : Config d) := wide_spanAt k x s r η ∧ ¬fork x s r η

theorem wide_chosen_join (hd : 2 ≤ d) (hr : 1 ≤ r) (hs : s ≤ r) (h : wide_healthy k x s r η)
    (hy : inside y x s) (he : through η x r y) :
    y ∈ cluster (clip η x (4*r)) (chosen x s r η) := by
  by_contra hn
  exact h.2 ⟨_,chosen_near _ _ _ _,wide_chosen_long k hd hr hs h.1,y,hy,he,hn⟩

theorem wide_adjacent (hd : 2 ≤ d) (hr : 1 ≤ r) (hs : s ≤ r)
    (hx : wide_healthy k x s r η) (hy : wide_healthy k y s r η)
    {e : Site d} (he : inside e 0 1) (hxy : y = x + embed (8*r) e)
    (hxz : inside x z (8*r)) (hyz : inside y z (8*r+1)) :
    chosen y s r η ∈ cluster (clip η z (24*r+8*k*r)) (chosen x s r η) := by
  by_cases hn : e = 0
  · have eq : y = x := by simp [hxy,hn,show embed (8*r) (0 : Site d) = 0 by funext i;simp [embed]]
    rw [eq]
    exact expand hxz (by omega) (wide_chosen_join k hd hr hs hx (chosen_near _ _ _ _) (wide_chosen_long k hd hr hs hx.1))
  obtain ⟨a,ha,b,hb,hc⟩ := hx.1 e he hn
  have hy' : inside b y s := hxy.symm ▸ hb
  have ht : b ∈ cluster η a := enlarge (fun _ h => (clip_inside h).2) _ hc
  have hu := route_through hr hs ha (remote hr hs he hn hb) ht
  have hh : inside (-e) 0 1 := by intro i; simpa using he i
  have hxy' : x = y + embed (8*r) (-e) := by
    rw [hxy];funext i;simp [embed]
  have hv := route_through hr hs hy' (remote (x:=y) hr hs hh (neg_ne_zero.mpr hn)
    (show inside a (y + embed (8*r) (-e)) s by rw [← hxy']; exact ha)) (back ht)
  exact splice (expand hxz (by omega) (wide_chosen_join k hd hr hs hx ha hu))
    (splice (expand hxz (by omega) hc) (back (expand hyz (by omega) (wide_chosen_join k hd hr hs hy hy' hv))))

def wide_mesh (hd : 2 ≤ d) (hr : 1 ≤ r) (hs : s ≤ r) : Block d (24*r+8*k*r) where
  pick u := chosen (snap (8*r) u) s r
  good u := wide_healthy k (snap (8*r) u) s r
  near u ω := concat (chosen_near _ _ _ _) (snap_near (by omega) u) (by omega)
  read u ω ν h := chosen_local fun w hw =>
    h w (concat hw (snap_near (by omega) u) (by omega))
  localGood u ω ν h := and_congr
    (wide_span_local k fun w hw => h w (concat hw (snap_near (by omega) u) (by omega)))
    (not_congr (fork_local fun w hw => h w (concat hw (snap_near (by omega) u) (by omega))))
  join u v ω hv hu hv' := by
    let f := indexAt (d:=d) (8*r)
    have h : inside (f v) (f u) 1 :=
      coarse_near (by omega) (show inside v u (1*(8*r)) from fun i => (hv i).trans (by omega))
    have h' : inside (f v - f u) 0 1 := by intro i; simpa using h i
    have e : snap (8*r) v = snap (8*r) u + embed (8*r) (f v - f u) := by
      funext i;simp [snap,embed,f,mul_sub]
    exact wide_adjacent k hd hr hs hu hv' h' e (snap_near (by omega) u)
      (concat (snap_near (by omega) v) hv le_rfl)


theorem wide_mesh_mass (p : unitInterval) (hd : 2 ≤ d) (hr : 1 ≤ r) (hs : s ≤ r) :
    massLE p (wide_mesh k hd hr hs) ((↑(2*(3+k)+1:ℕ):ℝ)^d * (wide_missing k d p s r + risk d p s r)) := by
  intro x
  have h (y : Site d) :
      (law d p).real {η | ¬wide_healthy k y s r η} ≤ wide_missing k d p s r + risk d p s r := by
    rw [← wide_missing_eq k p y,← risk_eq p y]
    have he : {η | ¬wide_healthy k y s r η} ⊆ {η | ¬wide_spanAt k y s r η} ∪ {η | fork y s r η} := by
      intro η hη
      change ¬wide_spanAt k y s r η ∨ fork y s r η
      change ¬(wide_spanAt k y s r η ∧ ¬fork y s r η) at hη
      tauto
    exact (measureReal_mono he).trans (measureReal_union_le _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show (#(grid x (3+k) (8*r)):ℝ) ≤ (↑(2*(3+k)+1:ℕ):ℝ)^d by exact_mod_cast grid_size x (3+k) (8*r))
    (show 0 ≤ wide_missing k d p s r + risk d p s r from add_nonneg measureReal_nonneg measureReal_nonneg))
  apply failure_union p _ (fun y => {η | ¬wide_healthy k y s r η}) _ _ (fun y _ => h y)
  intro η he
  change ¬∀ z, inside z x (24*r+8*k*r) → wide_healthy k (snap (8*r) z) s r η at he
  push Not at he
  obtain ⟨z,hz,hg⟩ := he
  exact ⟨_,on_grid (by omega) (show inside z x ((3+k)*(8*r)) by rw [show (3+k)*(8*r)=24*r+8*k*r by ring];exact hz),hg⟩

def wide_penalty (d : ℕ) := 2*cut d*(↑(2*(3+k)+1:ℕ):ℝ)^d

theorem wide_penalty_pos (d : ℕ) : 0 < wide_penalty k d := by unfold wide_penalty cut Renormalization.factor; positivity

theorem wide_mesh_gap (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (hr : 1 ≤ r) (hs : s ≤ r)
    (hl : wide_penalty k d * wide_missing k d p s r ≤ 1) (hf : wide_penalty k d * risk d p s r ≤ 1) :
    positiveGap d p := by
  let v := (↑(2*(3+k)+1:ℕ):ℝ)^d * (wide_missing k d p s r + risk d p s r)
  have hv : cut d * v ≤ 1 := by unfold wide_penalty at hl hf;unfold v;linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (fee d (24*r+8*k*r) * v)
  obtain ⟨t,ht,B,hB⟩ := contract p hd (m:=m) _ (by omega) (wide_mesh_mass k p hd hr hs)
    hv (show fee d (24*r+8*k*r) * v ≤ (m:ℝ)+1 by linarith)
  exact finite_scale_gap p B hd ht hp hp' hB

def wide_corridors (d : ℕ) (p : unitInterval) :=
  ∃ s, ∀ R : ℕ, ∃ r ≥ R, wide_penalty k d * wide_missing k d p s r ≤ 1

theorem wide_gap_of_corridors (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hpu : (p:ℝ) < u) (hu : (u:ℝ) < 1)
    (h : wide_corridors k d p) : positiveGap d u := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨R,hR⟩ := small_fork d s hp hpu _ (wide_penalty_pos k d)
  obtain ⟨r,hr,hl⟩ := hs (R+s+1)
  obtain ⟨q,hq,hq',hf⟩ := hR r (by omega)
  apply Density.positive_lift (by omega) (hp.trans hq) hq'.le hu
  exact wide_mesh_gap k hd (hp.trans hq) (hq'.trans hu) (by omega) (by omega)
    ((mul_le_mul_of_nonneg_left (wide_missing_le k d s r hq.le) (wide_penalty_pos k d).le).trans hl) hf


end
end Shore
#print axioms Shore.wide_gap_of_corridors

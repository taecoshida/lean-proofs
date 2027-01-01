module
public import SeedSpan
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Seeds
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p u : unitInterval}

def healthy (x : Site d) (s r : ℕ) (η : Config d) := spanAt x s r η ∧ ¬fork x s r η

theorem chosen_join (hd : 2 ≤ d) (hr : 1 ≤ r) (hs : s ≤ r) (h : healthy x s r η)
    (hy : inside y x s) (he : through η x r y) :
    y ∈ cluster (clip η x (4*r)) (chosen x s r η) := by
  by_contra hn
  exact h.2 ⟨_,chosen_near _ _ _ _,chosen_long hd hr hs h.1,y,hy,he,hn⟩

theorem expand (h : inside y x t) {a b : Site d} {m k : ℕ}
    (ht : t+m ≤ k) (he : b ∈ cluster (clip η y m) a) : b ∈ cluster (clip η x k) a := by
  apply enlarge _ _ he
  intro z hz
  obtain ⟨hi,ho⟩ := clip_inside hz
  simp [clip,ho,concat hi h (show m+t ≤ k by omega)]

theorem adjacent (hd : 2 ≤ d) (hr : 1 ≤ r) (hs : s ≤ r)
    (hx : healthy x s r η) (hy : healthy y s r η)
    {e : Site d} (he : inside e 0 1) (hxy : y = x + embed (8*r) e)
    (hxz : inside x z (8*r)) (hyz : inside y z (8*r+1)) :
    chosen y s r η ∈ cluster (clip η z (24*r)) (chosen x s r η) := by
  by_cases hn : e = 0
  · have eq : y = x := by simp [hxy,hn,show embed (8*r) (0 : Site d) = 0 by funext i;simp [embed]]
    rw [eq]
    exact expand hxz (by omega) (chosen_join hd hr hs hx (chosen_near _ _ _ _) (chosen_long hd hr hs hx.1))
  obtain ⟨a,ha,b,hb,hc⟩ := hx.1 e he hn
  have hy' : inside b y s := hxy.symm ▸ hb
  have ht : b ∈ cluster η a := enlarge (fun _ h => (clip_inside h).2) _ hc
  have hu := route_through hr hs ha (remote hr hs he hn hb) ht
  have hh : inside (-e) 0 1 := by intro i; simpa using he i
  have hxy' : x = y + embed (8*r) (-e) := by
    rw [hxy];funext i;simp [embed]
  have hv := route_through hr hs hy' (remote (x:=y) hr hs hh (neg_ne_zero.mpr hn)
    (show inside a (y + embed (8*r) (-e)) s by rw [← hxy']; exact ha)) (back ht)
  exact splice (expand hxz (by omega) (chosen_join hd hr hs hx ha hu))
    (splice (expand hxz (by omega) hc) (back (expand hyz (by omega) (chosen_join hd hr hs hy hy' hv))))

theorem chosen_local (h : ∀ z, inside z x (4*r+1) → η z = ξ z) :
    chosen x s r η = chosen x s r ξ := by
  have he : clip η x (4*r+1) = clip ξ x (4*r+1) := by
    funext z
    unfold clip
    split
    next hz => exact h _ hz
    rfl
  let sel (ζ : Config d) := if h : ∃ a, inside a x s ∧ ∃ z ∈ cluster ζ a, ¬inside z x (4*r)
    then h.choose else x
  exact congrArg sel he

def mesh (hd : 2 ≤ d) (hr : 1 ≤ r) (hs : s ≤ r) : Block d (24*r) where
  pick u := chosen (snap (8*r) u) s r
  good u := healthy (snap (8*r) u) s r
  near u ω := concat (chosen_near _ _ _ _) (snap_near (by omega) u) (by omega)
  read u ω ν h := chosen_local fun w hw =>
    h w (concat hw (snap_near (by omega) u) (by omega))
  localGood u ω ν h := and_congr
    (span_local fun w hw => h w (concat hw (snap_near (by omega) u) (by omega)))
    (not_congr (fork_local fun w hw => h w (concat hw (snap_near (by omega) u) (by omega))))
  join u v ω hv hu hv' := by
    let f := indexAt (d:=d) (8*r)
    have h : inside (f v) (f u) 1 :=
      coarse_near (by omega) (show inside v u (1*(8*r)) from fun i => (hv i).trans (by omega))
    have h' : inside (f v - f u) 0 1 := by intro i; simpa using h i
    have e : snap (8*r) v = snap (8*r) u + embed (8*r) (f v - f u) := by
      funext i;simp [snap,embed,f,mul_sub]
    exact adjacent hd hr hs hu hv' h' e (snap_near (by omega) u)
      (concat (snap_near (by omega) v) hv le_rfl)


end
end Seeds
#print axioms Seeds.adjacent
#print axioms Seeds.mesh

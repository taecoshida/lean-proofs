module
public import BoundaryLabels
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Seeds
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p u : unitInterval}

def wind (d t : ℕ) := box (0 : Site d) (t+1) \ box (0 : Site d) t

def through (η : Config d) (x : Site d) (r : ℕ) (y : Site d) :=
  ∃ z ∈ cluster (clip η x (4*r+1)) y, ¬inside z x (4*r)

def fork (x : Site d) (s r : ℕ) (η : Config d) :=
  ∃ a, inside a x s ∧ through η x r a ∧
  ∃ b, inside b x s ∧ through η x r b ∧ b ∉ cluster (clip η x (4*r)) a

theorem fork_local (h : ∀ z, inside z x (4*r+1) → η z = ξ z) :
    fork x s r η ↔ fork x s r ξ := by
  have he (k : ℕ) (hk : k ≤ 4*r+1) : clip η x k = clip ξ x k := by
    funext z
    unfold clip
    split
    next hi => exact h _ (fun i => (hi i).trans hk)
    rfl
  unfold fork through
  rw [he (4*r+1) le_rfl,he (4*r) (by omega)]

theorem exit_at (hx : inside x y t) (hz : z ∈ cluster η x) (ho : ¬inside z y t) :
    ∃ v, inside v y (t+1) ∧ ¬inside v y t ∧ v ∈ cluster (clip η y (t+1)) x := by
  obtain ⟨m,hm⟩ := hz
  suffices h : ∀ k v, walk η x k v → (inside v y t ∧ v ∈ cluster (clip η y (t+1)) x) ∨
      ∃ w, inside w y (t+1) ∧ ¬inside w y t ∧ w ∈ cluster (clip η y (t+1)) x from
    (h m z hm).resolve_left fun e => ho e.1
  intro k v hv
  induction k generalizing v with
  | zero =>
    obtain ⟨rfl,hv⟩ := hv
    exact .inl ⟨hx,0,rfl,by simp [clip,hv,show inside x y (t+1) from fun i => (hx i).trans (by omega)]⟩
  | succ k ih =>
    obtain ⟨⟨w,hw,hn⟩,hv⟩ := hv
    rcases ih w hw with ⟨hi,ℓ,hℓ⟩|ha
    · have he : inside v y (t+1) := concat (near_step hn) hi (by omega)
      have hg : v ∈ cluster (clip η y (t+1)) x := ⟨ℓ+1,⟨w,hℓ,hn⟩,by simp [clip,hv,he]⟩
      exact (em (inside v y t)).elim (fun h => .inl ⟨h,hg⟩) fun h => .inr ⟨v,he,h,hg⟩
    exact .inr ha

theorem reaches_edge (hx : inside x 0 r) (ha : inside y x s) (hs : s ≤ r)
    (ht : 2*r ≤ t) (ht' : t+1 ≤ 3*r) (he : through η x r y) :
    ∃ v ∈ wind d t, v ∈ cluster (clip η 0 (t+1)) y := by
  obtain ⟨z,hz,ho⟩ := he
  have hv : z ∈ cluster η y := enlarge (fun _ h => (clip_inside h).2) _ hz
  obtain ⟨v,hv,hv',hv''⟩ := exit_at (concat ha hx (show s+r ≤ t by omega)) hv
    (fun h => ho (concat h (Links.flip hx) (by omega)))
  exact ⟨_,mem_sdiff.mpr ⟨box_mem.mpr hv,fun h => hv' (box_mem.mp h)⟩,hv''⟩

theorem connect_full (hx : inside y x s) (hy : inside z x s)
    (h : ∀ i, inside i x s → η i = true) : z ∈ cluster η y := by
  have coordinate (a b : Site d) (ha : inside a x s) (hb : inside b x s)
      (hab : inside b a 1) : b ∈ cluster η a := by
    let f (S : Finset (Fin d)) : Site d := fun i => if i ∈ S then b i else a i
    have hf (S : Finset (Fin d)) : f S ∈ cluster η a := by
      induction S using Finset.induction_on with
      | empty => exact ⟨0,by funext i; simp [f],h _ (by simpa [f] using ha)⟩
      | @insert i S hi ih =>
        by_cases he : b i = a i
        · have heq : f (insert i S) = f S := by
            funext j
            by_cases hj : j = i
            · subst j; simp [f,he]
            simp [f,hj]
          exact heq.symm ▸ ih
        obtain ⟨l,hl⟩ := ih
        refine ⟨l+1,⟨_,hl,⟨(i,decide (b i > a i)),?_⟩⟩,h _ ?_⟩
        · funext j
          by_cases hj : j = i
          · subst j
            have := hab i
            simp [f,hi]
            split <;> omega
          simp [f,hj]
        intro j
        simp only [f]
        split
        · exact hb j
        exact ha j
    simpa [f] using hf univ
  exact interpolate (fun a => inside a x s) (fun a b => b ∈ cluster η a)
    (fun _ _ _ => splice) (fun a b he ha hb => coordinate a b ha hb he) hx hy (fun _ ha _ => ha)

end
end Seeds
#print axioms Seeds.exit_at
#print axioms Seeds.reaches_edge

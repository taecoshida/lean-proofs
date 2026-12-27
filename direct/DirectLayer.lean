import QAddresses

/- Adapted from the MIT-licensed line-sum-palomar four-letter construction
   (Tae Coshida, 2026). Here the number of slots equals the alphabet size. -/
namespace GQ.Direct
open Q4 (Supported Primitive Magnitudes code code_separates)
open GQ.Star
variable {m : ℕ}
variable {I R X Y : Type*}

def restrict (p : Grid (m+4) (Option I)) : Grid (m+4) I := fun i => p (some i)

def extend (x : Grid (m+4) I) (t : Fin (m+4)) : Grid (m+4) (Option I)
  | none => t
  | some i => x i

@[simp] theorem restrict_extend (x : Grid (m+4) I) (t : Fin (m+4)) :
    restrict (extend x t) = x := rfl

@[simp] theorem extend_none (x : Grid (m+4) I) (t : Fin (m+4)) : extend x t none = t := rfl

@[simp] theorem extend_restrict (p : Grid (m+4) (Option I)) :
    extend (restrict p) (p none) = p := by
  funext i
  cases i <;> rfl

def layer [AddCommGroup R] (F H : Grid (m+4) I → R) (p : Grid (m+4) (Option I)) : R :=
  if p none = 0 then F (restrict p)
  else if p none = 1 then - H (restrict p)
  else if p none = 2 then H (restrict p) - F (restrict p)
  else 0

@[simp] theorem layer_zero [AddCommGroup R] (F H : Grid (m+4) I → R) (x : Grid (m+4) I) :
    layer F H (extend x 0) = F x := by simp [layer]

@[simp] theorem layer_one [AddCommGroup R] (F H : Grid (m+4) I → R) (x : Grid (m+4) I) :
    layer F H (extend x 1) = - H x := by simp [layer]

@[simp] theorem layer_two [AddCommGroup R] (F H : Grid (m+4) I → R) (x : Grid (m+4) I) :
    layer F H (extend x 2) = H x - F x := by simp [layer]

@[simp] theorem layer_three [AddCommGroup R] (F H : Grid (m+4) I → R) (x : Grid (m+4) I) :
    layer F H (extend x 3) = 0 := by simp [layer]

variable [DecidableEq I]

theorem update_none (p : Grid (m+4) (Option I)) (t : Fin (m+4)) :
    Function.update p none t = extend (restrict p) t := by
  funext i
  cases i <;> simp [extend, restrict, Function.update]

theorem update_some (p : Grid (m+4) (Option I)) (i : I) (t : Fin (m+4)) :
    Function.update p (some i) t = extend (Function.update (restrict p) i t) (p none) := by
  funext j
  cases j with
  | none => simp [extend, Function.update]
  | some j =>
    by_cases hj : j = i
    · subst j; simp [extend]
    · simp [extend, restrict, Function.update_of_ne, hj]


theorem sum_three [AddCommGroup R] (u : Fin (m+4) → R)
    (hu : ∀ a, a ≠ 0 → a ≠ 1 → a ≠ 2 → u a = 0) :
    (∑ a, u a) = u 0 + u 1 + u 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ ({0,1,2} : Finset (Fin (m+4))))]
  · simp [add_assoc]
  · intro i _ h
    simp at h
    exact hu i h.1 h.2.1 h.2.2

theorem layer_lines [AddCommGroup R] (F H : Grid (m+4) I → R)
    (hF : Lines F) (hH : Lines H) : Lines (layer F H) := by
  intro i p
  cases i with
  | none =>
    simp only [update_none]
    rw [sum_three _ (by intro a h₀ h₁ h₂; simp [layer,h₀,h₁,h₂])]
    simp only [layer_zero,layer_one,layer_two]
    abel
  | some i =>
    simp only [update_some,layer,extend_none,restrict_extend]
    by_cases h₀ : p none = 0
    · simp [h₀,hF i (restrict p)]
    by_cases h₁ : p none = 1
    · simp [h₁,hH i (restrict p)]
    by_cases h₂ : p none = 2 <;>
      simp [h₀,h₁,h₂,Finset.sum_sub_distrib,hH i (restrict p),hF i (restrict p)]

theorem slice_lines [AddCommGroup R] (g : Grid (m+4) (Option I) → R)
    (hg : Lines g) (t : Fin (m+4)) : Lines (fun x => g (extend x t)) := by
  intro j x
  simpa only [update_some, restrict_extend, extend_none] using hg (some j) (extend x t)

theorem layer_decompose {F H : Grid (m+4) I → ℚ} {g : Grid (m+4) (Option I) → ℚ}
    (hg : Lines g) (hs : Supported (layer F H) g) :
    ∃ f h : Grid (m+4) I → ℚ, Lines f ∧ Lines h ∧ Supported F f ∧ Supported H h ∧
      (∀ x, F x = H x → f x = h x) ∧ g = layer f h := by
  let f : Grid (m+4) I → ℚ := fun x => g (extend x 0)
  let h : Grid (m+4) I → ℚ := fun x => - g (extend x 1)
  have hfl : Lines f := slice_lines g hg 0
  have hhl : Lines h := by
    intro j x
    have hh := slice_lines g hg 1 j x
    dsimp [h]
    rw [Finset.sum_neg_distrib, hh, neg_zero]
  have hfs : Supported F f := by
    intro x hx
    dsimp [f]
    apply hs
    simpa using hx
  have hhs : Supported H h := by
    intro x hx
    dsimp [h]
    rw [hs _ (by simp [hx]), neg_zero]
  have hz3 (x : Grid (m+4) I) (a : Fin (m+4)) (h₀ : a ≠ 0) (h₁ : a ≠ 1) (h₂ : a ≠ 2) :
      g (extend x a) = 0 := hs _ (by simp [layer,h₀,h₁,h₂])
  have hz2 (x : Grid (m+4) I) : g (extend x 2) = h x - f x := by
    have hg' := hg none (extend x 0)
    simp only [update_none, restrict_extend] at hg'
    rw [sum_three _ (hz3 x)] at hg'
    dsimp [f, h]
    linarith
  refine ⟨f, h, hfl, hhl, hfs, hhs, ?_, ?_⟩
  · intro x hx
    have h0 := hs (extend x 2) (by simp [hx])
    rw [hz2] at h0
    linarith
  · funext p
    rw [← extend_restrict p]
    generalize p none = a
    by_cases h₀ : a = 0
    · simp [h₀,f]
    by_cases h₁ : a = 1
    · simp [h₁,h]
    by_cases h₂ : a = 2
    · rw [h₂,hz2,layer_two]
    rw [hz3 _ a h₀ h₁ h₂]
    simp [layer,h₀,h₁,h₂]

theorem layer_circuit {F H : Grid (m+4) I → ℚ}
    (hlF : Lines F) (hlH : Lines H) (hn : F ≠ 0)
    (hmatch : ∀ x, F x ≠ 0 → H x ≠ 0 → F x = H x)
    (hpair : ∀ f h : Grid (m+4) I → ℚ, Lines f → Lines h →
      Supported F f → Supported H h →
      (∀ x, F x ≠ 0 → H x ≠ 0 → f x = h x) →
      ∃ k : ℚ, (∀ x, f x = k * F x) ∧ (∀ x, h x = k * H x)) :
    Circuit (layer F H) := by
  refine ⟨layer_lines F H hlF hlH, ?_, ?_⟩
  · intro h
    apply hn
    funext x
    have hx := congrFun h (extend x 0)
    simpa using hx
  · intro g hg hs
    obtain ⟨f,h,hfl,hhl,hfs,hhs,he,hg'⟩ := layer_decompose hg hs
    obtain ⟨k,hf,hh⟩ := hpair f h hfl hhl hfs hhs
      (fun x hx hy => he x (hmatch x hx hy))
    refine ⟨k, fun p => ?_⟩
    rw [hg']
    unfold layer
    split_ifs <;> simp [hf,hh,mul_sub]

omit [DecidableEq I] in theorem layer_magnitudes {F H : Grid (m+4) I → ℤ} {w : Y → ℤ}
    (hFm : Magnitudes F w)
    (hHm : ∀ x, H x = 0 ∨ ∃ y, |H x| = |w y|)
    (hmatch : ∀ x, F x ≠ 0 → H x ≠ 0 → F x = H x) :
    Magnitudes (layer F H) w := by
  refine ⟨?_, ?_⟩
  · intro p
    rw [← extend_restrict p]
    generalize p none = a
    by_cases h₀ : a = 0
    · rw [h₀, layer_zero]; exact hFm.1 _
    by_cases h₁ : a = 1
    · rw [h₁, layer_one]; simpa [abs_neg] using hHm (restrict p)
    by_cases h₂ : a = 2
    · rw [h₂, layer_two]
      by_cases hf : F (restrict p) = 0
      · simpa [hf] using hHm (restrict p)
      by_cases hh : H (restrict p) = 0
      · simpa [hh, abs_neg] using hFm.1 (restrict p)
      · left; rw [← hmatch _ hf hh, sub_self]
    · simp [layer,h₀,h₁,h₂]
  · intro y
    obtain ⟨x,hx⟩ := hFm.2 y
    exact ⟨extend x 0, by simpa using hx⟩

omit [DecidableEq I] in theorem rat_layer {F H : Grid (m+4) I → ℤ} :
    (fun p => ((layer (R := ℤ) F H p : ℤ) : ℚ)) = layer (R := ℚ) (fun x => (F x : ℚ)) (fun x => (H x : ℚ)) := by
  funext p
  unfold layer
  split_ifs <;> simp

#print axioms layer_circuit
#print axioms layer_magnitudes
end GQ.Direct

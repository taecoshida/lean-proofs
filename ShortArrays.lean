module
public import ShortFactors
@[expose] public section

open HomotopyTypes HomotopyTypes.Blocks
namespace SingleSlot.Quantitative
open Finset Layers
noncomputable section
variable {r k : ℕ}
variable {I : Type} (T : Type) [AddCommGroup T] [Finite T]
  (G : I → Type) [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)]

theorem small_arrays [Fintype I] [Nonempty I] (hk : 0 < k) (h : compatible T G k) :
    ∃ (l : ℕ) (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ),
      k*l ≤ (∑ i, Nat.log 2 (Nat.card (G i))) + k ∧
      (∀ j t, 0 < b j t) ∧ (∀ i j t, 0 < a i j t) ∧
      (∀ i j, Interlaced (a i j) (b j)) ∧
      Nonempty (T ≃+ (∀ j t, ZMod (b j t))) ∧
      ∀ i, Nonempty (G i ≃+ (∀ j t, ZMod (a i j t))) := by
  let u (i : I) := Nat.log 2 (Nat.card (G i))
  let N := ∑ i, u i
  let l := N / k + 1
  have hl : N ≤ l*k := by
    have := Nat.mod_add_div N k
    have := Nat.mod_lt N hk
    rw [show l*k = k*(N/k)+k by unfold l;ring]
    omega
  have hl' : k*l ≤ N+k := by
    unfold l
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hi (i : I) : u i ≤ N := single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_univ i)
  let i₀ := Classical.arbitrary I
  have hf₀ : Nat.log 2 (Nat.card T) ≤ l*k :=
    (Nat.log_mono_right (card_mono T G h i₀)).trans ((hi i₀).trans hl)
  obtain ⟨b,hb,⟨e⟩⟩ := compact_factors T hf₀
  choose a ha hf using fun i => compact_factors (G i) ((hi i).trans hl)
  let f := fun i => (hf i).some
  refine ⟨l,(fun j t => b (idx j t)),(fun i j t => a i (idx j t)),
    hl',fun _ _ => hb.1 _,fun i _ _ => (ha i).1 _,?_,⟨e.trans (by_slot b)⟩,
    fun i => ⟨(f i).trans (by_slot (a i))⟩⟩
  intro i j
  refine ⟨fun _ => hb.1 _,fun t => compare hb (ha i) e (f i) (k:=0)
    (fun p t => (h i p t).1) (idx j t) (idx j t) le_rfl,?_⟩
  intro t
  by_cases hh : t.val+1 < l
  · let u : Fin l := ⟨t.val+1,hh⟩
    have he : t.succ = u.castSucc := Fin.ext rfl
    rw [he,before]
    exact compare (ha i) hb (f i) e (k:=k) (fun p t => (h i p t).2)
      (idx j u) (idx j t) (stride j t u rfl).le
  · have he : t.succ = Fin.last l := Fin.ext (by simp; omega)
    rw [he,final_order]
    exact one_dvd _
end
end SingleSlot.Quantitative
#print axioms SingleSlot.Quantitative.small_arrays

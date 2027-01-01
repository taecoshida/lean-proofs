module
public import Restriction
@[expose] public section

/-! Each update cost increases when the box is embedded at a pin.
Use the exact support of the function after imposing the pins. -/
open Finset PinnedSource Ordered MeasureTheory
open scoped Classical
namespace BoxTransfer
noncomputable section
variable {n d : ℕ} {e : Fin n ↪ Site d} {S : Finset (Site d)}
  {s : Site d} {f : Config d → ℝ} (p : unitInterval)

theorem all_terms (h : supported e S f) :
    PinnedSource.energy S p f = ∑ i, term S p f (e i) := by
  rw [PinnedSource.energy,tsum_eq_sum (s:=univ.map e),sum_map]
  intro z hz
  unfold term
  split_ifs with hs
  · rfl
  have he (η : Config d) : PinnedSource.localVar S p f z η = 0 := by
    have hm (b : Bool) : Function.update (pin S η) z b = pin S (Function.update η z b) := by
      funext y
      by_cases hy : y = z
      · simp [pin,hy,hs]
      simp only [pin,Function.update_of_ne hy]
    have eq : f (pin S (Function.update η z true)) = f (pin S (Function.update η z false)) := by
      apply h
      intro i
      have hn : e i ≠ z := fun he => hz (mem_map.mpr ⟨i,mem_univ _,he⟩)
      rw [Function.update_of_ne hn,Function.update_of_ne hn]
    simp [PinnedSource.localVar,hm,eq]
  simp [he]

theorem integrable_permission (x : Site d) (g : (Fin n → Bool) → ℝ) :
    Integrable (fun η => permission S x η * g (sample e η)) (law d p) := by
  have hi := (integrable p e g).indicator (measurable_allowed S x)
  have eq : (fun η => permission S x η * g (sample e η)) =
      Set.indicator {η | allowed S x η} (fun η => g (sample e η)) := by
    funext η
    by_cases h : allowed S x η <;> simp [permission,Set.indicator,h]
  rw [eq]
  exact hi

theorem term_le (hs : s ∈ S) (h : supported (shift e s) S f) (i : Fin n) :
    E (iid n p) point (fun x => grant e i x *
      localTerm p (restrict (shift e s) S f) i x.1) ≤ term S p f (shift e s i) := by
  by_cases hi : shift e s i ∈ S
  · simp only [term,ite_eq_left hi,term_off p f i hi,mul_zero]
    exact (Ordered.const (iid n p) point 0).le
  let v := localTerm p (restrict (shift e s) S f) i
  let u := fun x => grant e i (x,()) * v x
  have he := average p (shift e s) u
  change E _ _ (fun x => u x.1) ≤ _
  rw [← he,term,ite_eq_right hi]
  have hz (η : Config d) : PinnedSource.localVar S p f (shift e s i) η =
      v (sample (shift e s) η) := (term_eq p h i hi η).symm
  simp_rw [hz]
  apply integral_mono (integrable p (shift e s) u) (integrable_permission p _ v)
  intro η
  exact mul_le_mul_of_nonneg_right (grants e hs η i)
    (mul_nonneg (mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2)) (sq_nonneg _))

theorem energy_le (hs : s ∈ S) (h : supported (shift e s) S f) :
    box_energy p e (restrict (shift e s) S f) ≤ PinnedSource.energy S p f := by
  rw [all_terms p h,box_energy,Ordered.energy]
  apply sum_le_sum
  intro i _
  have he (x : State n Bool Unit) :
      Ordered.localVar (iid n p) i (fun z => restrict (shift e s) S f z.1) x =
        localTerm p (restrict (shift e s) S f) i x.1 := by
    rw [bernoulli_variance]
    rfl
  have eq := funext he
  rw [eq]
  exact term_le p hs h i
end
end BoxTransfer
#print axioms BoxTransfer.all_terms
#print axioms BoxTransfer.energy_le

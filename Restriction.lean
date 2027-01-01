module
public import ShiftPaths
@[expose] public section

/-! Restrict a cylinder function after first imposing all pins.
Updating a free coordinate commutes with this restriction. -/
open PinnedSource Ordered
open scoped Classical
namespace BoxTransfer
noncomputable section
variable {n d : ℕ} {e : Fin n ↪ Site d} {S : Finset (Site d)} {f : Config d → ℝ}

def supported (e : Fin n ↪ Site d) (S : Finset (Site d)) (f : Config d → ℝ) :=
  ∀ η ξ, (∀ i, η (e i) = ξ (e i)) → f (pin S η) = f (pin S ξ)

def restrict (e : Fin n ↪ Site d) (S : Finset (Site d)) (f : Config d → ℝ)
    (x : Fin n → Bool) := f (pin S (field e (x,())))

theorem recover (h : supported e S f) (η : Config d) :
    restrict e S f (sample e η) = f (pin S η) := by
  apply h
  intro i
  exact field_at _ _ _

theorem local_update (h : supported e S f) (η : Config d) (i : Fin n) (b : Bool)
    (hi : e i ∉ S) :
    restrict e S f (Function.update (sample e η) i b) =
      f (Function.update (pin S η) (e i) b) := by
  have he : Function.update (sample e η) i b = sample e (Function.update η (e i) b) := by
    funext j
    by_cases hj : j = i
    · simp [sample,hj]
    simp [sample,Function.update_of_ne hj,Function.update_of_ne (e.injective.ne hj)]
  rw [he,recover h]
  congr 1
  funext z
  by_cases hz : z = e i
  · simp [hz,pin,hi]
  simp only [pin,Function.update_of_ne hz]

theorem silent (f : Config d → ℝ) (x : Fin n → Bool) (i : Fin n) (b : Bool)
    (hi : e i ∈ S) :
    restrict e S f (Function.update x i b) = restrict e S f x := by
  unfold restrict
  congr 1
  funext z
  by_cases hz : z = e i
  · simp [hz,pin,hi]
  have hh : field e (Function.update x i b,()) z = field e (x,()) z := by
    by_cases hm : ∃ j, e j = z
    · obtain ⟨j,rfl⟩ := hm
      rw [field_at,field_at]
      exact Function.update_of_ne (β:=fun _ => Bool) (fun h => hz (congrArg e h)) b x
    simp [field,hm]
  simp only [pin,hh]

variable (p : unitInterval)

theorem mean_eq (h : supported e S f) :
    mean S p f = E (iid n p) point (fun x => restrict e S f x.1) := by
  rw [← average p e (restrict e S f)]
  simp only [mean,recover h]

theorem variance_eq (h : supported e S f) :
    PinnedSource.variance S p f = box_variance p (restrict e S f) := by
  let g := fun x => (restrict e S f x - mean S p f)^2
  have hv : PinnedSource.variance S p f = ∫ η, g (sample e η) ∂law d p := by
    simp only [PinnedSource.variance,g,recover h]
  rw [hv,average]
  simp only [box_variance,Ordered.variance,g,center,mean_eq p h,sq]
  rfl

def localTerm (p : unitInterval) (u : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) :=
  (p:ℝ)*(1-p)*(u (Function.update x i true) - u (Function.update x i false))^2

theorem term_eq (h : supported e S f) (i : Fin n) (hi : e i ∉ S) (η : Config d) :
    localTerm p (restrict e S f) i (sample e η) = PinnedSource.localVar S p f (e i) η := by
  simp only [localTerm,local_update h η i _ hi,PinnedSource.localVar]

theorem term_off (f : Config d → ℝ) (i : Fin n) (hi : e i ∈ S) (x) :
    localTerm p (restrict e S f) i x = 0 := by
  simp only [localTerm,silent f x i _ hi,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero]
end
end BoxTransfer
#print axioms BoxTransfer.variance_eq
#print axioms BoxTransfer.term_eq

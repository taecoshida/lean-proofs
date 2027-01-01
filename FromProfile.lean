module
public import IndexedFactors
public import Transversal
@[expose] public section

/-! Translate actual group profiles into interlaced lists for all slots. -/
namespace SingleSlot
open Finset Layers
noncomputable section
variable {r k : ℕ}

def idx (j : Fin k) (t : Fin r) : Fin (r*k) := finProdFinEquiv (t,j)
theorem stride (j : Fin k) (t u : Fin r) (h : u.val = t.val+1) :
    (idx j t).val + k = (idx j u).val := by
  change j.val+k*t.val+k = j.val+k*u.val
  rw [h,mul_add,mul_one,add_assoc]

def by_slot (m : Fin (r*k) → ℕ) :
    (∀ i, ZMod (m i)) ≃+ (∀ j : Fin k, ∀ t : Fin r, ZMod (m (idx j t))) where
  toFun x j t := x (idx j t)
  invFun y := (reindex (finProdFinEquiv : Fin r × Fin k ≃ Fin (r*k)) (fun i => ZMod (m i))).symm (fun z => y z.2 z.1)
  left_inv x := (reindex (finProdFinEquiv : Fin r × Fin k ≃ Fin (r*k)) (fun i => ZMod (m i))).symm_apply_apply x
  right_inv y := by
    funext j t
    exact congrFun ((reindex (finProdFinEquiv : Fin r × Fin k ≃ Fin (r*k)) (fun i => ZMod (m i))).apply_symm_apply
      (fun z => y z.2 z.1)) (t,j)
  map_add' _ _ := rfl

variable {I : Type} (T : Type) [AddCommGroup T] [Finite T]
  (G : I → Type) [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)]

def compatible (k : ℕ) : Prop :=
  ∀ i p t, profile T p t ≤ profile (G i) p t ∧ profile (G i) p t ≤ profile T p t + k

theorem no_slot (h : compatible T G 0) (i : I) : Nonempty (G i ≃+ T) := by
  obtain ⟨m,hm⟩ := invariant_factors T
  obtain ⟨n,hn⟩ := invariant_factors (G i)
  obtain ⟨b,hb,⟨e⟩⟩ := hm (m+n) (by omega)
  obtain ⟨a,ha,⟨f⟩⟩ := hn (m+n) (by omega)
  have he : a = b := by
    funext j
    exact Nat.dvd_antisymm (compare ha hb f e (k:=0) (fun p t => (h i p t).2) j j le_rfl)
      (compare hb ha e f (k:=0) (fun p t => (h i p t).1) j j le_rfl)
  subst a
  exact ⟨f.trans e.symm⟩

theorem arrays [Fintype I] (hk : 0 < k) (h : compatible T G k) :
    ∃ (l : ℕ) (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ),
      (∀ j t, 0 < b j t) ∧ (∀ i j t, 0 < a i j t) ∧
      (∀ i j, Interlaced (a i j) (b j)) ∧
      Nonempty (T ≃+ (∀ j t, ZMod (b j t))) ∧
      ∀ i, Nonempty (G i ≃+ (∀ j t, ZMod (a i j t))) := by
  obtain ⟨m,hm⟩ := invariant_factors T
  choose n hn using fun i => invariant_factors (G i)
  let l := m + univ.sup n
  have hl : l ≤ l*k := Nat.le_mul_of_pos_right _ hk
  obtain ⟨b,hb,⟨e⟩⟩ := hm (l*k) ((Nat.le_add_right _ _).trans hl)
  have hi (i : I) : n i ≤ l*k :=
    (le_sup (f:=n) (mem_univ i)).trans ((Nat.le_add_left _ _).trans hl)
  choose a ha hf using fun i => hn i _ (hi i)
  let f := fun i => (hf i).some
  refine ⟨l,(fun j t => b (idx j t)),(fun i j t => a i (idx j t)),
    fun _ _ => hb.1 _,fun i _ _ => (ha i).1 _,?_,⟨e.trans (by_slot b)⟩,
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
end SingleSlot
#print axioms SingleSlot.no_slot
#print axioms SingleSlot.arrays

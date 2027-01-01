module
public import Digits
public import Pivot
@[expose] public section

noncomputable section
namespace OB
open Finset
variable {V T I : Type} [Fintype V] [DecidableEq V] [Fintype T]
variable (X : Complex V T)

/-- A signed boundary row, chosen once and for all. -/
def Row (f : (T → ℤ) → ℤ) : Prop :=
  ∃ u v : V, ∀ x, X.boundary x u v = f x

theorem row_dvd {f : (T → ℤ) → ℤ} (h : Row X f) {r : ℤ} {x : T → ℤ}
    {y : cycles (univ : Finset V)} (e : X.A x = r • y) : r ∣ f x := by
  obtain ⟨u,v,a⟩ := h
  rw [← a]
  exact ⟨y.val u v,congrFun (congrFun (congrArg Subtype.val e) u) v⟩

/-- A certificate uses row identities only. A two-term link handles a spoke
or an ear. In a digit the shared cdz coordinate cancels in the sum of
the cu and du rows. The last step uses the bu row for the root. -/
inductive Probe (v : V) : T → Prop
  | seen (t : T) (h : v ∈ X.tri t) : Probe v t
  | link {a b : T} (p : Probe v a)
      (h : Row X (fun x => x b - x a) ∨ Row X (fun x => x b + x a)) : Probe v b
  | digit {a b g t : T} (p : Probe v g)
      (h₁ : Row X (fun x => x a + x b + x g))
      (h₂ : ∃ u w u' w' : V, ∀ x, X.boundary x u w + X.boundary x u' w' =
        x a + x b + x t ∨ X.boundary x u w + X.boundary x u' w' =
        x a + x b - x t) : Probe v t

theorem probe_dvd {v : V} {t : T} (p : Probe X v t)
    {r : ℤ} {x : T → ℤ} {y : cycles (univ : Finset V)}
    (e : X.A x = r • y) (s : ∀ a, v ∈ X.tri a → r ∣ x a) : r ∣ x t := by
  induction p with
  | seen t ht => exact s t ht
  | @link a b _ h ih =>
    rcases h with h|h
    · simpa using dvd_add (row_dvd X h e) ih
    · simpa using dvd_sub (row_dvd X h e) ih
  | @digit a b g t _ h₁ h₂ ih =>
    have ab : r ∣ x a + x b := by simpa using dvd_sub (row_dvd X h₁ e) ih
    obtain ⟨u,w,u',w',hh⟩ := h₂
    have d (i j : V) : r ∣ X.boundary x i j :=
      row_dvd X (f := fun z => X.boundary z i j) ⟨i,j,fun _ => rfl⟩ e
    have H := dvd_add (d u w) (d u' w')
    rcases hh x with h|h <;> rw [h] at H
    · simpa using dvd_sub H ab
    · simpa using dvd_sub ab H

namespace Rows
variable {X} [Fintype I] [DecidableEq T]

def select (a : I ↪ T) : (T → ℤ) →ₗ[ℤ] (I → ℤ) where
  toFun x i := x (a i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def sectionMap (a : I ↪ T) : (I → ℤ) →ₗ[ℤ] (T → ℤ) where
  toFun y t := ∑ i, if a i = t then y i else 0
  map_add' x y := by
    funext i
    simp [ite_add_zero,← sum_add_distrib]
  map_smul' r x := by
    funext t
    simp [mul_sum,mul_ite]

omit [Fintype T] in
theorem split (a : I ↪ T) (y : I → ℤ) : select a (sectionMap a y) = y := by
  classical
  funext i
  simp [select,sectionMap]

structure Tests (X : Complex V T) (d : I → ℕ) where
  E : (T → ℤ) ≃ₗ[ℤ] cycles (univ : Finset V)
  close : I ↪ T
  untouched : ∀ t, (∀ i, close i ≠ t) → E (Pivot.col t) = X.A (Pivot.col t)
  lengths : I → ℕ
  out : ∀ a i, Digit.Output (lengths i) (d i) (a i)
    (E.symm (X.A (sectionMap close a)) (close i))
  paths : ∀ v i, Probe X v (close i)

variable {d : I → ℕ} (D : Tests X d)

theorem same (x : T → ℤ) (h : select D.close x = 0) : D.E x = X.A x := by
  have a : ∑ t, x t • Pivot.col t = x := by
    ext j; simp [Pivot.col,Pi.single_apply]
  rw [← a,map_sum,map_sum]
  apply sum_congr rfl
  intro t _
  by_cases ht : ∃ i, D.close i = t
  · obtain ⟨i,rfl⟩ := ht
    have z : x (D.close i) = 0 := congrFun h i
    simp [z]
  · rw [map_smul,map_smul,D.untouched t (not_exists.mp ht)]

def corr := ((D.E.symm.toLinearMap.comp X.A).comp (sectionMap D.close)) - sectionMap D.close

def cut : Cut X d where
  E := D.E
  l := select D.close
  right := fun y => ⟨sectionMap D.close y,split _ _⟩
  c := corr D
  change x := by
    let y := sectionMap D.close (select D.close x)
    have h : select D.close (x-y) = 0 := by rw [map_sub,split,sub_self]
    have e := congrArg D.E.symm (same D (x-y) h)
    rw [LinearEquiv.symm_apply_apply,map_sub,map_sub] at e
    change D.E.symm (X.A x) = x + (D.E.symm (X.A y) - y)
    rw [sub_eq_iff_eq_add.mp e.symm]; abel
  gain a i := by
    change a i + (D.E.symm (X.A (sectionMap D.close a)) (D.close i) -
      sectionMap D.close a (D.close i)) = _
    rw [Digit.decode (D.out a i),show sectionMap D.close a (D.close i) = a i
        from congrFun (split _ _) i]
    abel

theorem readable : (cut D).Readable := by
  intro v r _ x y hy hc i
  exact probe_dvd X (D.paths v i) hy hc
end Rows
end OB

module
public import Star
@[expose] public section

noncomputable section
namespace OB.Pivot
open Finset
variable {T : Type} [Fintype T] [DecidableEq T]
variable (B : (T → ℤ) →ₗ[ℤ] (T → ℤ)) (stage : T → ℕ)
def col (t : T) : T → ℤ := Pi.single t 1
/-- Parallel pivots in one stage may not interfere. Signs may differ. -/
structure Triangular : Prop where
  unit : ∀ t, B (col t) t * B (col t) t = 1
  earlier : ∀ t u, stage u ≤ stage t → u ≠ t → B (col t) u = 0

theorem action (x : T → ℤ) (u : T) : B x u = ∑ t, x t * B (col t) u := by
  have a : ∑ t, x t • col t = x := by
    ext j; simp [col,Pi.single_apply]
  calc
    _ = B (∑ t, x t • col t) u := by rw [a]
    _ = _ := by simp only [map_sum,map_smul]; simp

variable {B stage}
theorem injective (h : Triangular B stage) : Function.Injective B := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have zero (k : ℕ) : ∀ u, stage u < k → x u = 0 := by
    induction k with
    | zero => intro u hu; omega
    | succ k ih =>
      intro u hu
      have a := action B x u
      rw [hx,Pi.zero_apply,sum_eq_single_of_mem u (mem_univ u)] at a
      · have q := congrArg (fun t => t * B (col u) u) a
        simpa [mul_assoc,h.unit] using q.symm
      · intro t _ ht
        by_cases lt : stage t < k
        · rw [ih t lt,zero_mul]
        · rw [h.earlier t u (by omega) (Ne.symm ht),mul_zero]
  funext t; exact zero (stage t + 1) _ (by omega)

theorem surjective (h : Triangular B stage) : Function.Surjective B := by
  intro y
  have build (k : ℕ) : ∃ x, ∀ u, stage u < k → B x u = y u := by
    induction k with
    | zero => exact ⟨0,by intro u hu; omega⟩
    | succ k ih =>
      obtain ⟨x,hx⟩ := ih
      let z := fun t => if stage t = k then (y t - B x t) * B (col t) t else 0
      refine ⟨x + z,fun u hu => ?_⟩
      rw [map_add,Pi.add_apply,action B z,sum_eq_single_of_mem u (mem_univ u)]
      · by_cases he : stage u = k
        · simp [z,he,mul_assoc,h.unit]
        · simp [z,he,hx u (by omega)]
      · intro t _ ht
        by_cases he : stage t = k
        · rw [h.earlier t u (by omega) (Ne.symm ht),mul_zero]
        · simp [z,he]
  obtain ⟨x,hx⟩ := build (univ.sup stage + 1)
  exact ⟨x, funext (fun t => hx t (Nat.lt_succ_of_le (le_sup (mem_univ t))))⟩

def shear (u v : T) (r : ℤ) : (T → ℤ) →ₗ[ℤ] (T → ℤ) where
  toFun x := x + (r*x u) • col v
  map_add' x y := by
    simp only [Pi.add_apply,mul_add,add_smul]
    abel
  map_smul' k x := by
    simp only [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul,RingHom.id_apply]
    rw [mul_left_comm]

omit [Fintype T] in
theorem undo {u v : T} (ne : u ≠ v) (r : ℤ) (x : T → ℤ) :
    shear u v (-r) (shear u v r x) = x := by
  have a : shear u v r x u = x u := by simp [shear,col,ne]
  change shear u v r x + (-r * (shear u v r x) u) • col v = x
  rw [a,neg_mul,neg_smul]
  change (x + (r*x u) • col v) + -((r*x u) • col v) = x
  abel

omit [Fintype T] in
theorem shear_bij {u v : T} (ne : u ≠ v) (r : ℤ) : Function.Bijective (shear u v r) :=
  ⟨Function.LeftInverse.injective (g := shear u v (-r)) (undo ne r),
    fun x => ⟨shear u v (-r) x,by simpa using undo ne (-r) x⟩⟩

/-- Permuting raw rows and columns alone need not make the matrix triangular.
A finite sequence of integral elementary column additions is permitted. -/
inductive Eliminable : ((T → ℤ) →ₗ[ℤ] (T → ℤ)) → (T → ℕ) → Prop
  | done {A s} : Triangular A s → Eliminable A s
  | add {A : (T → ℤ) →ₗ[ℤ] (T → ℤ)} {s : T → ℕ} {u v : T} {r : ℤ} (ne : u ≠ v)
      (step : Eliminable (A.comp (shear u v r)) s) : Eliminable A s

theorem bijective (h : Eliminable B stage) : Function.Bijective B := by
  induction h with
  | done h => exact ⟨injective h,surjective h⟩
  | @add A s u v r ne _ ih =>
    constructor
    · intro a b e
      obtain ⟨x,rfl⟩ := (shear_bij ne r).2 a
      obtain ⟨y,rfl⟩ := (shear_bij ne r).2 b
      exact congrArg _ (ih.1 e)
    · intro a
      obtain ⟨x,hx⟩ := ih.2 a
      exact ⟨_,hx⟩

variable {V : Type} [Fintype V] [LinearOrder V]
def reindex (o : V) (idx : T ≃ Star.Chord o) : Star.Z V ≃ₗ[ℤ] (T → ℤ) :=
  (Star.coordinates o).trans (LinearEquiv.funCongrLeft ℤ ℤ idx)
def basis (o : V) (idx : T ≃ Star.Chord o) (L : (T → ℤ) →ₗ[ℤ] Star.Z V)
    (h : Eliminable ((reindex o idx).toLinearMap.comp L) stage) :
    (T → ℤ) ≃ₗ[ℤ] Star.Z V :=
  LinearEquiv.ofBijective L ⟨by
    intro x y e
    apply (bijective h).1
    simp only [LinearMap.comp_apply,e],by
    intro z
    obtain ⟨x,hx⟩ := (bijective h).2 (reindex o idx z)
    exact ⟨x,(reindex o idx).injective hx⟩⟩
end OB.Pivot

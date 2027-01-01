module
public import Assembly
@[expose] public section

noncomputable section
namespace OB.Profile
open Finset
variable {I : Type}
abbrev K (h : ℕ) (G : Type) [AddCommGroup G] := {x : G // (2^h : ℕ) • x = 0}
abbrev Z (a : ℕ) := ZMod (2^a)

theorem scale (h a : ℕ) (x : Z a) :
    (2^h : ℕ) • x = 0 ↔ 2^a ∣ 2^h * x.val := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul,ZMod.natCast_zmod_val,nsmul_eq_mul]

theorem oneFactor (h a : ℕ) : Fintype.card (K h (Z a)) = 2^min h a := by
  rcases le_total a h with e|e
  · have all (x : Z a) : (2^h : ℕ) • x = 0 :=
      (scale h a x).mpr (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 e) _)
    let f : K h (Z a) ≃ Z a := ⟨Subtype.val,fun x => ⟨x,all x⟩,fun _ => rfl,fun _ => rfl⟩
    rw [Fintype.card_congr f, ZMod.card,min_eq_right e]
  · let c := 2^(a-h)
    have pos : 0 < c := pow_pos (by decide) _
    have eq : 2^a = 2^h*c := by rw [show c = 2^(a-h) from rfl, ← pow_add, Nat.add_sub_of_le e]
    have bound (x : Fin (2^h)) : x.val * c < 2^a := by
      rw [eq]; exact Nat.mul_lt_mul_of_pos_right x.isLt pos
    have ok (x : Fin (2^h)) : (2^h : ℕ) • ((↑(x.val*c)) : Z a) = 0 := by
      rw [scale,ZMod.val_natCast_of_lt (bound x),eq]
      exact mul_dvd_mul_left _ (dvd_mul_left _ _)
    let f : Fin (2^h) → K h (Z a) := fun x => ⟨_,ok x⟩
    have read (x : Fin (2^h)) : (f x).val.val = x.val*c := ZMod.val_natCast_of_lt (bound x)
    have bij : Function.Bijective f := by
      constructor
      · intro x y hxy
        have t := congrArg (fun z : K h (Z a) => z.val.val) hxy
        simp only [read] at t
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right pos t)
      · intro y
        have t := (scale h a y.val).mp y.property
        have tt := dvd_trans (dvd_of_eq eq.symm) t
        have v := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide) _) tt
        have b : y.val.val / c < 2^h := (Nat.div_lt_iff_lt_mul pos).mpr (lt_of_lt_of_eq y.val.val_lt eq)
        refine ⟨⟨_,b⟩,Subtype.ext ?_⟩
        apply ZMod.val_injective
        rw [read]
        exact Nat.div_mul_cancel v
    rw [← Fintype.card_congr (Equiv.ofBijective f bij),Fintype.card_fin,min_eq_left e]

abbrev Family (e : I → ℕ) := (i : I) → Z (e i)
def prof [Fintype I] (e : I → ℕ) (h : ℕ) := ∑ i, min h (e i)

variable [Fintype I] [DecidableEq I]
theorem torsion (e : I → ℕ) (h : ℕ) :
    Fintype.card (K h (Family e)) = 2^prof e h := by
  let f : K h (Family e) ≃ ((i : I) → K h (Z (e i))) :=
    ⟨fun x i => ⟨x.val i,congrFun x.property i⟩,
     fun y => ⟨fun i => (y i).val,funext (fun i => (y i).property)⟩,
     fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr f,Fintype.card_pi]
  simp only [oneFactor,prod_pow_eq_pow_sum,prof]

theorem invariant {e f : I → ℕ} (a : Family e ≃+ Family f) (h : ℕ) :
    prof e h = prof f h := by
  let b : K h (Family e) ≃ K h (Family f) :=
    Equiv.subtypeEquiv a.toEquiv (by
      intro x
      change _ ↔ (2^h : ℕ) • a x = 0
      rw [← map_nsmul, map_eq_zero_iff a a.injective])
  have q := Fintype.card_congr b
  rw [torsion,torsion] at q
  exact (Nat.pow_right_inj (by decide : 1 < 2)).mp q
end OB.Profile

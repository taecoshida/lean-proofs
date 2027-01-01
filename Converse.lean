module
public import Cut
@[expose] public section

noncomputable section
namespace OB
open Finset Module
variable {V T U : Type} [Fintype V] [DecidableEq V] [Fintype T] [Fintype U]

omit [DecidableEq V] in
theorem divide_mem {r : ℤ} (hr : r ≠ 0) {z : V → V → ℤ} {S : Finset V}
    (h : r • z ∈ cycles S) : z ∈ cycles S := by
  obtain ⟨a,b,c⟩ := h
  refine ⟨fun i j => ?_,fun i => ?_,fun i hi j => ?_⟩
  · apply smul_right_injective ℤ hr
    dsimp only
    rw [smul_neg]
    exact a i j
  · apply smul_right_injective ℤ hr
    dsimp only
    rw [smul_zero,smul_sum]
    exact b i
  · apply smul_right_injective ℤ hr
    dsimp only
    rw [smul_zero]
    exact c i hi j

theorem Complex.detect_iff (X : Complex V T) (ind : X.Indep) :
    X.Detect ↔ ∀ S : Finset V, S ≠ univ → Module.IsTorsionFree ℤ (X.H S) := by
  refine ⟨fun hd _ hs => X.free_card hd hs,?_⟩
  intro free v r hr x y he hx
  let S : Finset V := univ.erase v
  have hs : S ≠ univ := fun e => (show v ∉ S by simp [S]) (e.symm ▸ mem_univ v)
  let _ := free S hs
  let a : X.Faces S → ℤ := fun t => x t.val
  let z := X.extend S a
  have diff (t : T) : r ∣ x t - z t := by
    by_cases h : X.tri t ⊆ S
    · simp [z, Complex.extend,h,a]
    · have ht : v ∈ X.tri t := by
        by_contra hv
        apply h
        intro u hu
        exact mem_erase.mpr ⟨fun e => hv (e ▸ hu),mem_univ _⟩
      simpa [z,Complex.extend,h] using hx t ht
  choose b hb using diff
  have eq : z = x - r • b := by
    funext t
    change z t = x t - r * b t
    rw [← hb]
    abel
  have hy : X.boundary z = r • (y - X.boundary b) := by
    rw [eq]
    have e : X.A (x - r • b) = X.A x - r • X.A b := by rw [map_sub,map_smul]
    change X.boundary (x - r • b) = _
    rw [show X.boundary (x - r • b) = X.boundary x - r • X.boundary b from
      congrArg Subtype.val e,he,smul_sub]
  let w : cycles S := ⟨y - X.boundary b,divide_mem hr (hy ▸ X.mem_boundary S a)⟩
  have hw : r • w ∈ LinearMap.range (X.d S) := ⟨a,Subtype.ext hy⟩
  have hf := (Submodule.Quotient.mk_eq_zero _).mpr hw
  rw [Submodule.Quotient.mk_smul] at hf
  have hw' : (Submodule.Quotient.mk w : X.H S) = 0 := by
    have t : Function.Injective (fun z : X.H S => r • z) := smul_right_injective (X.H S) hr
    apply t
    dsimp only
    rw [smul_zero]
    exact hf
  obtain ⟨c,hc⟩ := (Submodule.Quotient.mk_eq_zero _).mp hw'
  have ez : z = r • X.extend S c := by
    apply ind
    rw [hy]
    have e : X.boundary (X.extend S c) = y - X.boundary b := congrArg Subtype.val hc
    rw [← e]
    exact congrArg Subtype.val (map_smul X.A r (X.extend S c)).symm
  intro t
  refine ⟨b t + X.extend S c t,?_⟩
  have ht := hb t
  rw [ez,Pi.smul_apply,smul_eq_mul] at ht
  rw [mul_add,← ht]
  abel

theorem perm_card {S R : Finset V} (h : S.card = R.card) :
    ∃ p : Equiv.Perm V, ∀ i, i ∈ S ↔ p i ∈ R := by
  have c : Fintype.card {v // v ∈ S} = Fintype.card {v // v ∈ R} := by
    simpa only [Fintype.card_coe] using h
  let a := Fintype.equivOfCardEq c
  let b := Fintype.equivOfCardEq (show Fintype.card {v // v ∉ S} = Fintype.card {v // v ∉ R}
    by rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,c])
  refine ⟨Equiv.subtypeCongr a b, fun i => ?_⟩
  by_cases h : i ∈ S
  · simp [Equiv.subtypeCongr,h]
  · simpa [Equiv.subtypeCongr,h] using (b ⟨i,h⟩).property

theorem match_of_deck {X : Complex V T} {Y : Complex V U}
    (xi : X.Indep) (yi : Y.Indep) (d : Deck X Y) : Match X Y := by
  obtain ⟨e,h⟩ := d
  refine ⟨e,fun S => ?_⟩
  obtain ⟨hc,⟨f⟩,_⟩ := h S
  obtain ⟨p,hp⟩ := perm_card hc
  have hr := (transport _ _ p hp).finrank_eq
  rw [← X.rank xi,← Y.rank yi,f.toIntLinearEquiv.finrank_eq] at hr
  exact ⟨Nat.add_left_cancel hr,p,hp⟩

theorem deck_iff {X : Complex V T} {Y : Complex V U}
    (xi : X.Indep) (yi : Y.Indep) (xd : X.Detect) (yd : Y.Detect) :
    Deck X Y ↔ Match X Y := ⟨match_of_deck xi yi,deck_of_match xi yi xd yd⟩
end OB

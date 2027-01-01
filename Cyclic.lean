module
public import Zero
public import Gates
@[expose] public section

open Finset HomotopyTypes Interference
namespace N.Frame
variable {n r L : ℕ} [NeZero n] (P : Frame n r L) (b : ℕ → Bool)
noncomputable def R : Set (Face n) := {q | P.C b table q ≠ 0}
def last := P.tri (P.B L) (inp L true).1 (inp L true).2 (extra (alt L))
noncomputable def E : Set (Face n) := {F | Legal (r:=r) F ∧
    (facetSum (P.C b table) F = 0 ∨ F = P.last)}
noncomputable def K := complexOf (r+2) (P.R b) (P.E b)
theorem extras : IsExtra (r+2) (P.E b) := fun _ h => h.1
theorem shapes : ∀ q ∈ P.R b, ⊥ ∉ q ∧ q.card = r+2 := by
  intro q h
  obtain ⟨i,hi,e,he,rfl⟩ := P.supp b table q h
  exact ⟨P.nob (P.bs hi) _,by rw [P.fcard (P.bs hi) he,P.bc hi]⟩
theorem lastMem : P.last ∈ P.E b := by
  have v : (inp L true).2 < extra (alt L) := by unfold inp; cases alt L <;> decide
  exact ⟨P.triLeg le_rfl (sorted L true) v,Or.inr rfl⟩
def root := P.face (P.B 0) (inp 0 false)
def order := (fast P.sys b L).natAbs
theorem sizePos : 0 < P.order b := by
  have h := Interference.pos (runs P.sys b L) L le_rfl
  unfold order
  omega
lemma facet_mul {H : Type} [AddCommGroup H] (c : Face n → ℤ) (z : H) (F : Face n) :
    facetSum (fun q => c q • z) F = facetSum c F • z := by
  simp only [facetSum,smul_eq_mul,sum_smul,mul_smul]
lemma other : ∀ d, (table false d).f (1,3) = 0 := by
  intro d; cases d <;> decide +kernel
theorem solve (H : Type) [AddCommGroup H] (g : Face n → H) (hg : Satisfies (P.R b) (P.E b) g) :
    P.order b • g P.root = 0 ∧ ∀ q, g q = P.C b table q • g P.root := by
  let z := g P.root
  have hx : P.Null b table (fun q => g q - P.C b table q • z) := by
    constructor
    · intro q eq
      rw [hg.1 q (fun ne => ne eq),eq,zero_smul,sub_zero]
    · intro F hf he
      have u := hg.2 F ⟨hf,Or.inl he⟩
      have e := facet_mul (P.C b table) z F
      rw [he,zero_smul] at e
      simp only [facetSum,smul_sub,sum_sub_distrib] at u e ⊢
      rw [u,e,sub_zero]
    · rw [P.first,one_smul]; exact sub_self _
  have all : ∀ q, g q = P.C b table q • z := fun q => sub_eq_zero.mp (hx.all other q)
  refine ⟨?_,all⟩
  have e := hg.2 _ (P.lastMem b)
  rw [funext all,facet_mul,last,P.endSum] at e
  have h : fast P.sys b L • z = 0 := by
    rcases P.orient_pm (le_refl L) with a|a <;> simpa [a] using e
  rcases Int.natAbs_eq (fast P.sys b L) with w|w <;> rw [w] at h <;>
    simpa [order,z] using h

theorem toMod :
    Satisfies (P.R b) (P.E b) (fun q => (Pi.single () (P.C b table q : ZMod (P.order b)) : Unit → ZMod (P.order b))) := by
  let m := P.order b
  let u : Unit → ZMod m := fun _ => 1
  have eq : (fun q => (Pi.single () (P.C b table q : ZMod m) : Unit → ZMod m)) =
      fun q => P.C b table q • u := by
    funext q j; cases j; simp [u,zsmul_eq_mul]
  rw [eq]
  constructor
  · intro q hq
    have h : P.C b table q = 0 := by by_contra e; exact hq e
    simp [h]
  · intro F hf
    rw [facet_mul]
    rcases hf.2 with h|h
    · rw [h,zero_smul]
    · rw [h,last,P.endSum]
      have z : (fast P.sys b L : ZMod m) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact Int.natAbs_dvd.mpr (dvd_refl _)
      ext j
      simp [u,zsmul_eq_mul,z]

theorem cyclic :
    Nonempty (Homology (P.K b) (r+2) ≃+ (Unit → ZMod (P.order b))) := by
  refine homology_iso (P.extras b) (fun _ : Unit => P.order b) (P.shapes b) (P.C b table)
    (fun _ => ()) (P.toMod b) ?_ ?_
  · intro H inst g hg
    have h := P.solve b H g hg
    exact ⟨fun _ => g P.root,fun _ => h.1,fun q _ _ => h.2 q⟩
  · intro _
    exact ⟨P.root,show P.C b table P.root ≠ 0 by rw [root,P.first]; decide,rfl,P.first b table false⟩

theorem cardinal : Nat.card (Homology (P.K b) (r+2)) = P.order b := by
  let : NeZero (P.order b) := ⟨(P.sizePos b).ne'⟩
  obtain ⟨e⟩ := P.cyclic b
  rw [Nat.card_congr e.toEquiv,Nat.card_pi]
  simp [Nat.card_eq_fintype_card,ZMod.card]
#print axioms cardinal
end N.Frame

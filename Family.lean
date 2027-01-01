module
public import Switched
public import Rational
@[expose] public section


/-! An actual family of exchanges on a common vertex set. The maps
`del` and `add` are chosen before the subset of summands. -/
open Finset
namespace HomotopyTypes

def RealizesTree {V : Type} [LinearOrder V] [Fintype V] (d : ℕ) (T : Set (Finset V))
    (G : Type) [AddCommGroup G] : Prop :=
  IsComplex T ∧ (∀ v, {v} ∈ T) ∧ (∀ F, F.card ≤ d → F ∈ T) ∧
  (∀ F ∈ T, F.card ≤ d+1) ∧ (∃ F ∈ T, F.card = d+1) ∧
  (topFaces d T).ncard = (Fintype.card V - 1).choose d ∧ RationalAcyclic T ∧
  Nonempty (Homology T d ≃+ G) ∧ ∀ j, j ≠ d → Subsingleton (Homology T j)

def Exchanges (V : Type) [LinearOrder V] [Fintype V] {ι : Type} (d : ℕ) (m : ι → ℕ) : Prop :=
  ∃ (T : Set (Finset V)) (del add : ι → Finset V),
    RealizesTree d T (∀ i, ZMod (m i)) ∧
    Function.Injective del ∧ Function.Injective add ∧
    (∀ i, del i ∈ topFaces d T ∧ add i ∉ T ∧ (add i).card = d+1) ∧
    ∀ J : Set ι, RealizesTree d ((T \ del '' J) ∪ add '' J)
      (∀ i : {i // i ∉ J}, ZMod (m i.val))

namespace Blocks.Setup
variable {V : Type} [LinearOrder V] [Fintype V] [OrderBot V] {s k N : ℕ} {A : Type} [LinearOrder A]
  {ι : Type} {D : Setup V s k N A ι}

def removeFace (D : Setup V s k N A ι) (i : ι) := insert ⊥ (D.output i)
def addFace (D : Setup V s k N A ι) (i : ι) := insert ⊥ (D.entry i)

omit [Fintype V] in
theorem cone_inj {q r : Finset V} (h : ⊥ ∉ q) (h' : ⊥ ∉ r)
    (e : insert ⊥ q = insert ⊥ r) : q = r := by
  simpa only [erase_insert h,erase_insert h'] using congrArg (fun F : Finset V => F.erase ⊥) e

omit [Fintype V] in
theorem output_spec (D : Setup V s k N A ι) (i : ι) :
    ⊥ ∉ D.output i ∧ (D.output i).card = k+2 :=
  wide_spec (D:=D) ⟨_,_,_,_,D.output_live i,rfl⟩

omit [Fintype V] in
theorem remove_inj (D : Setup V s k N A ι) : Function.Injective D.removeFace :=
  fun i j e => D.output_inj (cone_inj (D.output_spec i).1 (D.output_spec j).1 e)

omit [Fintype V] in
theorem add_inj (D : Setup V s k N A ι) : Function.Injective D.addFace :=
  fun i j e => D.entry_inj (cone_inj (R_spec (D.entry_mem i)).1 (R_spec (D.entry_mem j)).1 e)

omit [Fintype V] in
theorem cone_mem (D : Setup V s k N A ι) (J : Set ι) {q : Finset V}
    (h : ⊥ ∉ q) (hc : q.card = k+2) :
    insert ⊥ q ∈ D.poly J ↔ q ∉ D.switched J := by
  constructor
  · rintro (h1 | ⟨u,h1,_,hn,e⟩ | h1)
    · rw [card_insert_of_notMem h,hc] at h1; omega
    · exact (cone_inj h h1 e).symm ▸ hn
    · exact ((relations_spec _ h1).2 (mem_insert_self _ _)).elim
  · exact fun hn => Or.inr (Or.inl ⟨q,h,hc,hn,rfl⟩)

omit [Fintype V] in
theorem base_switched (D : Setup V s k N A ι) : D.switched ∅ = D.R := by
  simp [switched]

omit [Fintype V] in
theorem exchange_eq (D : Setup V s k N A ι) (J : Set ι) :
    D.poly J = (D.poly ∅ \ D.removeFace '' J) ∪ D.addFace '' J := by
  ext F
  by_cases hx : F ∈ D.addFace '' J
  · obtain ⟨i,h,rfl⟩ := hx
    have hs := R_spec (D.entry_mem i)
    exact iff_of_true ((D.cone_mem J hs.1 hs.2).mpr (entry_off h)) (Or.inr ⟨i,h,rfl⟩)
  by_cases hy : F ∈ D.removeFace '' J
  · obtain ⟨i,h,rfl⟩ := hy
    have hs := D.output_spec i
    exact iff_of_false (fun hm => (D.cone_mem J hs.1 hs.2).mp hm (Or.inr ⟨i,h,rfl⟩))
      (fun hm => hm.elim (fun h' => h'.2 ⟨i,h,rfl⟩) hx)
  have he : ∀ q : Finset V, F = insert ⊥ q → (q ∈ D.switched J ↔ q ∈ D.R) := by
    intro q e
    have ha : q ∉ D.entry '' J := by
      rintro ⟨i,h,rfl⟩
      exact hx ⟨i,h,e.symm⟩
    have hb : q ∉ D.output '' J := by
      rintro ⟨i,h,rfl⟩
      exact hy ⟨i,h,e.symm⟩
    simp [switched,ha,hb]
  simp only [Set.mem_union,Set.mem_sdiff,hy,hx,not_false_eq_true,and_true,or_false]
  unfold poly
  rw [base_switched]
  constructor
  · rintro (h|⟨q,h1,h2,h3,h4⟩|h)
    · exact .inl h
    · exact .inr (.inl ⟨q,h1,h2,mt (he q h4).mpr h3,h4⟩)
    · exact .inr (.inr h)
  · rintro (h|⟨q,h1,h2,h3,h4⟩|h)
    · exact .inl h
    · exact .inr (.inl ⟨q,h1,h2,mt (he q h4).mp h3,h4⟩)
    · exact .inr (.inr h)

omit [Fintype V] in
theorem restrict_iso (D : Setup V s k N A ι) (J : Set ι) :
    Nonempty ((∀ i, ZMod (D.orderAt J i)) ≃+ ∀ i : {i // i ∉ J}, ZMod (D.m i.val)) := by
  classical
  let M := fun i => ZMod (D.orderAt J i)
  let f : (∀ i, M i) →+ (∀ i : {i // i ∉ J}, M i.val) :=
    { toFun := fun x i => x i.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro x y e
      funext i
      by_cases hi : i ∈ J
      · have : Subsingleton (M i) := by simp [M,orderAt,hi]; infer_instance
        exact Subsingleton.elim _ _
      · exact congrFun e ⟨i,hi⟩
    · intro x
      refine ⟨fun i => if h : i ∈ J then 0 else x ⟨i,h⟩,?_⟩
      funext i
      exact dite_eq_right i.property
  refine ⟨(AddEquiv.ofBijective f hf).trans (AddEquiv.piCongrRight fun i => ?_)⟩
  dsimp [M]
  exact (show ∀ a b : ℕ, a = b → (ZMod a ≃+ ZMod b) from fun a b h => by subst b; exact AddEquiv.refl _) _ _ (by simp [orderAt,i.property])

variable [Fintype ι]
theorem iso_all (D : Setup V s k N A ι) (J : Set ι) :
    Nonempty (Homology (D.poly J) (k+2) ≃+ ∀ i, ZMod (D.orderAt J i)) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl he =>
    let hs := D.empty_poly J
    exact ⟨{ toFun := fun _ => 0, invFun := fun _ => 0,
             left_inv := fun _ => Subsingleton.elim _ _, right_inv := fun _ => Subsingleton.elim _ _,
             map_add' := fun _ _ => by simp }⟩
  | inr hn =>
    let hi := Classical.inhabited_of_nonempty hn
    exact D.poly_iso J

theorem tree (D : Setup V s k N A ι) (J : Set ι) (hn : k+3 ≤ Fintype.card V)
    {G : Type} [AddCommGroup G] (e : (∀ i, ZMod (D.orderAt J i)) ≃+ G) :
    RealizesTree (k+2) (D.poly J) G := by
  obtain ⟨u⟩ := D.iso_all J
  have ho : ∀ j, j ≠ k+2 → Subsingleton (Homology (D.poly J) j) := by
    intro j hj
    rcases Nat.lt_trichotomy j (k+3) with h|rfl|h
    · exact homology_low (by omega)
    · exact D.poly_top J
    · exact homology_high relations_spec h
  refine ⟨complexOf_isComplex relations_spec,fun v => Or.inl (by simp),
    fun _ h => Or.inl h,fun _ h => card_le relations_spec h,?_,D.poly_count J,?_,⟨u.trans e⟩,ho⟩
  · have hpos : 0 < (topFaces (k+2) (D.poly J)).ncard := by
      rw [poly_count]; exact Nat.choose_pos (by omega)
    exact (Set.ncard_pos (Set.toFinite _)).mp hpos
  · apply rational_acyclic
    intro j
    by_cases h : j = k+2
    · subst j
      have : ∀ i, NeZero (D.orderAt J i) := fun i => ⟨(D.order_pos J i).ne'⟩
      exact Finite.of_equiv _ u.symm.toEquiv
    · have := ho j h
      infer_instance

theorem family (D : Setup V s k N A ι) (hn : k+3 ≤ Fintype.card V) :
    Exchanges V (k+2) D.m := by
  refine ⟨D.poly ∅,D.removeFace,D.addFace,D.tree ∅ hn ?_,D.remove_inj,D.add_inj,?_,?_⟩
  · have e : D.orderAt ∅ = D.m := by funext i; simp [orderAt]
    rw [e]; exact AddEquiv.refl _
  · intro i
    have ho := D.output_spec i
    have hi := R_spec (D.entry_mem i)
    refine ⟨⟨(D.cone_mem ∅ ho.1 ho.2).mpr (by rw [base_switched]; exact D.output_out i),?_⟩,?_,?_⟩
    · rw [removeFace,card_insert_of_notMem ho.1,ho.2]
    · intro h
      exact (D.cone_mem ∅ hi.1 hi.2).mp h (by rw [base_switched]; exact D.entry_mem i)
    · rw [addFace,card_insert_of_notMem hi.1,hi.2]
  · intro J
    rw [← D.exchange_eq]
    obtain ⟨e⟩ := D.restrict_iso J
    exact D.tree J hn e

end Blocks.Setup
end HomotopyTypes
#print axioms HomotopyTypes.Blocks.Setup.family

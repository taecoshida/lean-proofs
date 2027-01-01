module
public import CostReduction
@[expose] public section

/-! Five extra triangles give the difference of any two old edges, even
two copies of the same edge. The output uses two new vertices. -/
open Finset
namespace Triangular
variable {X : Type} [AddCommGroup X] {b n : ℕ} {D : Net X b} {u v : Edge}

theorem bounded_difference (h : D.below n) (hu : u ∈ D.R) (hv : v ∈ D.R) :
    ∃ E : Net X b, D.extendsTo E ∧ E.below (n+3) ∧ ∃ p ∈ E.R, p ∉ D.R ∧ E.w p = D.w v - D.w u := by
  have h1 := D.edges _ hu
  have h2 := D.edges _ hv
  have h3 := h.1 _ hu
  have h4 := h.1 _ hv
  have h5 : u.1 < n := by omega
  have h6 : v.1 < n := by omega
  let w := newWeight u v n D.w
  have old (p : Edge) (hp : p.2 < n) : w p = D.w p := ite_eq_left hp
  have orig (p : Edge) (hp : p ∈ D.R) : w p = D.w p := old p (h.1 p hp)
  have out : w (n+1,n+2) = D.w v - D.w u := by
    simp [w,newWeight,show n+1 ≠ v.1 by omega]
  have balance : (D.T ∪ steps u v n).card + b ≤ (D.R ∪ added u v n).card := by
    have hd : Disjoint D.R (added u v n) := by
      rw [disjoint_left]
      intro p hp he
      have := h.1 _ hp
      simp only [added,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;> simp_all only <;> omega
    rw [card_union_of_disjoint hd]
    have ha : (added u v n).card = 5 := by
      simp [added,h5.ne,h6.ne,show v.1 ≠ n+1 by omega]
    have ht : (steps u v n).card ≤ 5 := by
      unfold steps
      iterate 4 (apply le_trans (card_insert_le _ _); apply Nat.succ_le_succ)
      simp
    have := D.balance
    have := card_union_le D.T (steps u v n)
    omega
  refine ⟨⟨D.R ∪ added u v n,D.T ∪ steps u v n,w,?_,?_,balance,?_,?_,?_⟩,
    fun p hp => ⟨mem_union_left _ hp,orig p hp⟩,?_,(n+1,n+2),
    mem_union_right _ (by simp [added]),fun e => by have := h.1 _ e; simp at this,out⟩
  · intro p hp
    rcases mem_union.mp hp with ho|ha
    · exact D.edges p ho
    simp only [added,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  · intro t ht
    rcases mem_union.mp ht with ho|ha
    · exact D.triangles t ho
    simp only [steps,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  · constructor
    · intro p hp
      simp only [mem_union,added,mem_insert,mem_singleton,not_or] at hp
      simp [w,newWeight,D.ok.1 _ hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2]
    · intro t ht
      rcases mem_union.mp ht with ho|ha
      · have := D.triangles _ ho
        have hh := h.2 _ ho
        have hm : t.2.1 < n := by omega
        simpa only [law,w,newWeight,ite_eq_left hh,ite_eq_left hm] using D.ok.2 t ho
      simp only [steps,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl <;>
        simp [law,w,newWeight,h1.ne',h2.ne',h3,h4,h5.ne,h6.ne,h3.ne,h4.ne,
          show n+1 ≠ v.1 by omega,show v.2 ≠ n+1 by omega,add_sub_cancel]
  · intro H _ g hg
    let f := fun p : Edge => if p.2 < n then g p else 0
    have hf : good D.R D.T f := by
      constructor
      · intro p hp
        unfold f
        split_ifs with hl
        · apply hg.1
          rw [mem_union,added]
          simp only [mem_insert,mem_singleton,hp,false_or]
          rintro (rfl|rfl|rfl|rfl|rfl) <;> dsimp at hl <;> omega
        · rfl
      intro t ht
      have hm := (D.triangles t ht).2.trans (h.2 t ht)
      simpa only [law,f,ite_eq_left hm,ite_eq_left (h.2 t ht)] using hg.2 _ (mem_union_left _ ht)
    obtain ⟨L,hL⟩ := D.lift H f hf
    have eq (p : Edge) (hp : p ∈ D.R) : L (D.w p) = g p :=
      (hL p hp).trans (ite_eq_left (h.1 _ hp))
    have dead (p : Edge) (hp : n ≤ p.2) (hn : p ∉ added u v n) : g p = 0 :=
      hg.1 _ (fun he => (mem_union.mp he).elim (fun ho => (h.1 _ ho).not_ge hp) hn)
    have a := hg.2 (u.1,u.2,n+1) (mem_union_right _ (by simp [steps]))
    have c := hg.2 (v.1,v.2,n+2) (mem_union_right _ (by simp [steps]))
    have a' := hg.2 (u.1,n,n+1) (mem_union_right _ (by simp [steps]))
    have c' := hg.2 (v.1,n,n+2) (mem_union_right _ (by simp [steps]))
    have e := hg.2 (n,n+1,n+2) (mem_union_right _ (by simp [steps]))
    have z1 := dead (u.2,n+1) (by simp) (by simp [added,h1.ne',h3.ne])
    have z2 := dead (v.2,n+2) (by simp) (by simp [added,h2.ne',h4.ne,show v.2 ≠ n+1 by omega])
    have z3 := dead (u.1,n) le_rfl (by simp [added])
    have z4 := dead (v.1,n) le_rfl (by simp [added])
    simp only [law,Prod.mk.eta,z1,z2,z3,z4,add_zero,zero_add] at a c a' c' e
    have m := a'.symm.trans a
    have l := c'.symm.trans c
    rw [m,l] at e
    refine ⟨L,fun p hp => ?_⟩
    rcases mem_union.mp hp with ho|ha
    · rw [orig _ ho,eq _ ho]
    simp only [added,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;>
      simp [w,newWeight,show n+1 ≠ v.1 by omega,eq _ hu,eq _ hv,a,c,m,l,sub_eq_iff_eq_add'.mpr e]
  · intro H _ f g he
    apply D.unique
    intro p hp
    simpa only [orig p hp] using he p (mem_union_left _ hp)
  · constructor
    · intro p hp
      rcases mem_union.mp hp with ho|ha
      · exact (h.1 _ ho).trans (by omega)
      simp only [added,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
    intro p hp
    rcases mem_union.mp hp with ho|ha
    · exact (h.2 _ ho).trans (by omega)
    simp only [steps,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
end Triangular
#print axioms Triangular.bounded_difference

open Module
namespace Triangular
variable {X : Type} [AddCommGroup X] {b : ℕ}

theorem bounded_initial (u : Basis (Fin b) ℤ X) : ∃ D : Net X b, D.below (b+1) ∧ ∀ i, D.has (u i) := by
  classical
  let e (i : Fin b) : Edge := (i.val,i.val+1)
  have hi : Function.Injective e := fun _ _ h => Fin.ext (congrArg Prod.fst h)
  let w (p : Edge) : X := if h : ∃ i, e i = p then u h.choose else 0
  have he (i) : w (e i) = u i := by
    have h : ∃ j, e j = e i := ⟨i,rfl⟩
    simp only [w,dite_eq_left h,hi h.choose_spec]
  refine ⟨⟨univ.image e,∅,w,?_,by simp,?_,⟨?_,by simp⟩,?_,?_⟩,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact Nat.lt_succ_self _
  · simp [card_image_of_injective _ hi]
  · intro p hp
    simp only [mem_image,mem_univ,true_and] at hp
    exact dite_eq_right hp
  · intro H _ g _
    refine ⟨u.constr ℤ (fun i => g (e i)),fun p hp => ?_⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    rw [he,Basis.constr_basis]
  · intro H _ f g h
    apply u.ext
    intro i
    rw [← he]
    exact h _ (mem_image_of_mem _ (mem_univ i))

  · refine ⟨?_,by simp⟩
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact Nat.succ_lt_succ i.isLt
  · intro i
    exact ⟨e i,mem_image_of_mem e (mem_univ i),he i⟩
end Triangular
#print axioms Triangular.bounded_initial

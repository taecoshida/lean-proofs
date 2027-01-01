module
public import Difference
@[expose] public section

/-! Convert arbitrary integral relations into distinct edges in a
common network, without assuming any bound on the number of vertices. -/
open Finset Module
namespace Triangular
variable {X : Type} [AddCommGroup X] {b : ℕ}

theorem initial (u : Basis (Fin b) ℤ X) : Nonempty (Net X b) := by
  classical
  let e (i : Fin b) : Edge := (i.val,i.val+1)
  have hi : Function.Injective e := fun _ _ h => Fin.ext (congrArg Prod.fst h)
  let w (p : Edge) : X := if h : ∃ i, e i = p then u h.choose else 0
  have he (i) : w (e i) = u i := by
    have h : ∃ j, e j = e i := ⟨i,rfl⟩
    simp only [w,dite_eq_left h,hi h.choose_spec]
  refine ⟨⟨univ.image e,∅,w,?_,by simp,?_,⟨?_,by simp⟩,?_,?_⟩⟩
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

namespace Net
variable {D : Net X b} {x y : X}
def can (D : Net X b) (x : X) := ∀ E : Net X b, D.extendsTo E →
  ∃ F : Net X b, E.extendsTo F ∧ F.has x

theorem can.sub (hx : D.can x) (hy : D.can y) : D.can (x-y) := by
  intro E h
  obtain ⟨F,hf,ha⟩ := hx E h
  obtain ⟨L,hl,q,hq,hq'⟩ := hy F (h.trans hf)
  obtain ⟨p,hp,hp'⟩ := ha.keep hl
  obtain ⟨n,hn⟩ := L.bound
  obtain ⟨M,hm,r,hr,_,he⟩ := difference hn hq hp
  exact ⟨M,hf.trans (hl.trans hm),r,hr,by rw [he,hp',hq']⟩

theorem all (D : Net X b) (hb : 0 < b) (x : X) : D.can x := by
  have edge (p) (hp : p ∈ D.R) : D.can (D.w p) :=
    fun E h => ⟨E,E.ident,p,(h _ hp).1,(h _ hp).2⟩
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < D.R.card by have := D.balance; omega)
  have hz : D.can 0 := by simpa using (edge p hp).sub (edge p hp)
  have neg {a : X} (ha : D.can a) : D.can (-a) := by simpa using hz.sub ha
  let A : AddSubgroup X := {
    carrier := {a | D.can a}
    zero_mem' := hz
    neg_mem' := fun h => neg h
    add_mem' := fun {a c} h k => by
      change D.can (a+c)
      simpa using can.sub (show D.can a from h) (neg k) }
  let B := AddSubgroup.toIntSubmodule A
  have he : B.mkQ = 0 := by
    apply D.unique
    intro r hr
    exact (Submodule.Quotient.mk_eq_zero _).mpr (edge _ hr)
  exact (Submodule.Quotient.mk_eq_zero B).mp (show B.mkQ x = 0 by rw [he]; rfl)

theorem fresh (D : Net X b) (hb : 0 < b) (x : X) :
    ∃ E : Net X b, D.extendsTo E ∧ ∃ p ∈ E.R, p ∉ D.R ∧ E.w p = x := by
  obtain ⟨F,hf,ha⟩ := D.all hb x D D.ident
  obtain ⟨L,hl,q,hq,hq'⟩ := F.all hb 0 F F.ident
  obtain ⟨p,hp,hp'⟩ := ha.keep hl
  obtain ⟨_,hn⟩ := L.bound
  obtain ⟨M,hm,r,hr,hnot,he⟩ := difference hn hq hp
  exact ⟨M,hf.trans (hl.trans hm),r,hr,fun e => hnot ((hf.trans hl) _ e).1,
    by rw [he,hp',hq',sub_zero]⟩

theorem outputs {I : Type} [Fintype I] (v : I → X) (D : Net X b) (hb : 0 < b) :
    ∃ (E : Net X b) (e : I → Edge), Function.Injective e ∧ ∀ i, e i ∈ E.R ∧ E.w (e i) = v i := by
  classical
  suffices ∀ s : Finset I, ∃ (E : Net X b) (e : I → Edge), Set.InjOn e s ∧
      ∀ i ∈ s, e i ∈ E.R ∧ E.w (e i) = v i by
    obtain ⟨E,e,hi,he⟩ := this univ
    exact ⟨E,e,fun _ _ h => hi (mem_univ _) (mem_univ _) h,fun i => he i (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨D,fun _ => (0,0),by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨E,e,hj,he⟩ := ih
    obtain ⟨F,hf,p,hp,hn,hx⟩ := E.fresh hb (v i)
    let f := Function.update e i p
    have h₁ : f i = p := Function.update_self _ _ _
    have h₂ (j) (h : j ∈ s) : f j = e j :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    refine ⟨F,f,?_,?_⟩
    · intro a ha c hc heq
      change a ∈ insert i s at ha
      change c ∈ insert i s at hc
      rcases mem_insert.mp ha with rfl|ha₁ <;> rcases mem_insert.mp hc with rfl|hc₁
      · rfl
      · rw [h₁,h₂ _ hc₁] at heq
        exact False.elim (hn (heq.symm ▸ (he c hc₁).1))
      · rw [h₂ _ ha₁,h₁] at heq
        exact False.elim (hn (heq ▸ (he a ha₁).1))
      · rw [h₂ _ ha₁,h₂ _ hc₁] at heq
        exact hj ha₁ hc₁ heq
    · intro j h
      rcases mem_insert.mp h with rfl|h
      · rw [h₁]; exact ⟨hp,hx⟩
      rw [h₂ _ h]
      exact ⟨(hf _ (he _ h).1).1,((hf _ (he _ h).1).2).trans (he _ h).2⟩
end Net
end Triangular
#print axioms Triangular.Net.outputs

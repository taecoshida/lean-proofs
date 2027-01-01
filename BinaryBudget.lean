module
public import BoundedStep
@[expose] public section

open Finset
namespace Triangular.Net
variable {X : Type} [AddCommGroup X] {b n c m : ℕ} {x y : X} {D E : Net X b}

theorem below.grow (h : D.below n) (hn : n ≤ m) : D.below m :=
  ⟨fun p hp => (h.1 p hp).trans_le hn,fun p hp => (h.2 p hp).trans_le hn⟩

def makes (D : Net X b) (x : X) (c : ℕ) :=
  ∀ (E : Net X b) (n : ℕ), D.extendsTo E → E.below n →
    ∃ F : Net X b, E.extendsTo F ∧ F.below (n+c) ∧ F.has x

theorem has.free (h : D.has x) : D.makes x 0 :=
  fun E _ he hn => ⟨E,E.ident,hn,h.keep he⟩

theorem makes.pad (h : D.makes x c) (hc : c ≤ m) : D.makes x m := by
  intro E n he hn
  obtain ⟨F,hf,hl,hx⟩ := h E n he hn
  exact ⟨F,hf,hl.grow (by omega),hx⟩

theorem makes.keep (h : D.makes x c) (he : D.extendsTo E) : E.makes x c :=
  fun _ _ hf => h _ _ (he.trans hf)

theorem fresh_step (hn : D.below n) (hx : D.has x) (hy : D.has y) :
    ∃ F : Net X b, D.extendsTo F ∧ F.below (n+3) ∧
      ∃ r ∈ F.R, r ∉ D.R ∧ F.w r = x-y := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  exact bounded_difference hn hq hp

theorem makes.sub (hx : D.makes x c) (hy : D.makes y m) : D.makes (x-y) (c+m+3) := by
  intro E n he hn
  obtain ⟨F,hf,hl,hx'⟩ := hx E n he hn
  obtain ⟨G,hg,hm,hy'⟩ := hy F _ (he.trans hf) hl
  obtain ⟨L,hL,hb,p,hp,_,hw⟩ := fresh_step hm (hx'.keep hg) hy'
  exact ⟨L,hf.trans (hg.trans hL),hb.grow (by omega),p,hp,hw⟩

theorem makes.add (hx : D.makes x c) (hy : D.makes y m) (hz : D.has 0) :
    D.makes (x+y) (c+m+6) := by
  have h := hx.sub (hz.free.sub hy)
  simpa [sub_neg_eq_add,Nat.add_assoc] using h

/-- Double a computed register without paying twice for its computation. -/
theorem makes.double (hx : D.makes x c) (hz : D.has 0) :
    D.makes (x+x) (c+6) := by
  intro E n he hn
  obtain ⟨F,hf,hl,hx'⟩ := hx E n he hn
  obtain ⟨G,hg,hm,hy⟩ := (hx'.free.add hx'.free (hz.keep (he.trans hf))) F _ F.ident hl
  exact ⟨G,hf.trans hg,hm.grow (by omega),hy⟩

theorem binary (hz : D.has 0) (hx : D.has x) (u : ℕ) :
    D.makes (u • x) (12 * Nat.log 2 u) := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases hu : 2 ≤ u
    · have hi := (ih (u/2) (by omega)).double hz
      have hlog : 1 ≤ Nat.log 2 u := Nat.le_log_of_pow_le (by decide) hu
      rw [Nat.log_div_base] at hi
      rcases Nat.mod_two_eq_zero_or_one u with h|h
      · rw [show u • x = (u/2) • x + (u/2) • x from by rw [← add_smul]; congr 1; omega]
        exact hi.pad (by omega)
      have hh := hi.add hx.free hz
      rw [show u • x = (u/2) • x + (u/2) • x + x from by
        rw [← add_smul,← succ_nsmul]; congr 1; omega]
      exact hh.pad (by omega)
    have : u ≤ 1 := by omega
    interval_cases u
    · simpa using hz.free
    · simpa using hx.free

theorem accumulate {J : Type} (s : Finset J) (v : J → X) (a : J → ℕ)
    (h : ∀ i, D.makes (v i) (a i)) (hz : D.has 0) :
    D.makes (∑ i ∈ s, v i) (∑ i ∈ s, (a i + 6)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hz.free
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact ((h i).add ih hz).pad (by omega)

theorem bounded_outputs {J : Type} [Fintype J] (v : J → X) (a : J → ℕ)
    (h : ∀ i, D.makes (v i) (a i)) (hz : D.has 0) (hn : D.below n) :
    ∃ (E : Net X b) (e : J → Edge), E.below (n+∑ i, (a i + 3)) ∧
      Function.Injective e ∧ ∀ i, e i ∈ E.R ∧ E.w (e i) = v i := by
  classical
  suffices ∀ s : Finset J, ∃ (E : Net X b) (e : J → Edge), D.extendsTo E ∧
      E.below (n+∑ i ∈ s, (a i + 3)) ∧ Set.InjOn e s ∧
      ∀ i ∈ s, e i ∈ E.R ∧ E.w (e i) = v i by
    obtain ⟨E,e,_,hl,hi,he⟩ := this univ
    exact ⟨E,e,hl,fun _ _ => hi (mem_univ _) (mem_univ _),fun i => he i (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨D,fun _ => (0,0),D.ident,by simpa,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨E,e,he,hl,hj,hh⟩ := ih
    obtain ⟨F,hf,hb,hx⟩ := h i E _ he hl
    obtain ⟨L,hL,hc,p,hp,hnot,hw⟩ := fresh_step hb hx (hz.keep (he.trans hf))
    rw [sub_zero] at hw
    let f := Function.update e i p
    have kept (j) (hjs : j ∈ s) : f j = e j :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    have ne (j) (hjs : j ∈ s) : p ≠ f j := by
      rw [kept j hjs]
      exact fun eq => hnot (eq.symm ▸ (hf _ (hh _ hjs).1).1)
    have fi : f i = p := Function.update_self _ _ _
    refine ⟨L,f,he.trans (hf.trans hL),hc.grow (by rw [sum_insert hi];omega),?_,?_⟩
    · intro j hj' k hk' heq
      rcases mem_insert.mp hj' with rfl|hjs <;> rcases mem_insert.mp hk' with rfl|hks
      · rfl
      · exact False.elim (ne k hks (fi.symm.trans heq))
      · exact False.elim (ne j hjs (fi.symm.trans heq.symm))
      rw [kept _ hjs,kept _ hks] at heq
      exact hj hjs hks heq
    intro j hj'
    rcases mem_insert.mp hj' with rfl|hjs
    · rw [fi]; exact ⟨hp,hw⟩
    rw [kept _ hjs]
    obtain ⟨ha,ha'⟩ := (hf.trans hL) _ (hh j hjs).1
    exact ⟨ha,ha'.trans (hh j hjs).2⟩

end Triangular.Net
#print axioms Triangular.Net.binary
#print axioms Triangular.Net.bounded_outputs

module
public import WireBoard
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
open HomotopyTypes.Blocks Registers
variable {R H : Type} {s k N w p n : ℕ} {e : Color ↪ Fin w}

def frame [NeZero n] (h : n = 1+s+w*p) : Blocks.Frame (Fin n) s (Pool w p) where
  main i := ⟨i.1 + 1, by omega⟩
  aux u := ⟨s + 1 + ((ofLex u).1.val * p + (ofLex u).2.1),by
    have := Nat.mul_le_mul_right p (ofLex u).1.isLt
    rw [Nat.succ_mul] at this
    have := (ofLex u).2.isLt
    omega⟩
  main_mono i j h := by simp only [Fin.lt_def] at *; omega
  aux_mono u v h := by
    simp only [Fin.lt_def]
    rcases Prod.Lex.lt_iff.mp h with h | ⟨h1, h2⟩
    · have h3 := (ofLex u).2.isLt
      have := Nat.mul_le_mul_right p (show (ofLex u).1.val + 1 ≤ (ofLex v).1.val from h)
      rw [Nat.succ_mul] at this
      omega
    · have h2 : (ofLex u).2.1 < (ofLex v).2.1 := h2
      rw [h1]; omega
  main_lt_aux i x := by simp only [Fin.lt_def]; omega
  bot_lt_main i := by
    rw [bot_lt_iff_ne_bot]; intro he
    have : i.1 + 1 = 0 := congrArg Fin.val he
    omega
  bot_lt_aux x := by
    rw [bot_lt_iff_ne_bot]; intro he
    have : s + 1 + ((ofLex x).1.val * p + (ofLex x).2.1) = 0 := congrArg Fin.val he
    omega

variable [Fintype R]
theorem columns (hw : Fintype.card R + 13 ≤ w) (e : Color ↪ Fin w) :
    ∃ f : Col R ↪ Fin w, ∀ c, f (hue c) = e c := by
  have hs : Fintype.card (Pin R ⊕ Fin 3) ≤ Fintype.card ↥((Set.range e)ᶜ) := by
    rw [Fintype.card_compl_set,Fintype.card_range e]
    simp only [Pin,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,
      show Fintype.card Color = 8 by decide]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hs
  let a : Col R → Fin w := Sum.elim (fun x => (f (.inl x)).val)
    (Sum.elim e (fun x => (f (.inr x)).val))
  have mix (u : Pin R ⊕ Fin 3) (c : Color) : (f u).val ≠ e c :=
    fun h => (f u).property ⟨c,h.symm⟩
  have hi : Function.Injective a := by
    rintro (x|x|x) (y|y|y) h
    · exact congrArg Sum.inl (Sum.inl.inj (f.injective (Subtype.ext h)))
    · exact (mix _ _ h).elim
    · exact (Sum.inl_ne_inr (f.injective (Subtype.ext h))).elim
    · exact (mix _ _ h.symm).elim
    · exact congrArg (fun c => hue (R:=R) c) (e.injective h)
    · exact (mix _ _ h.symm).elim
    · exact (Sum.inr_ne_inl (f.injective (Subtype.ext h))).elim
    · exact (mix _ _ h).elim
    exact congrArg (fun x => wrk (R:=R) x) (Sum.inr.inj (f.injective (Subtype.ext h)))
  exact ⟨⟨a,hi⟩,fun _ => rfl⟩

variable [DecidableEq R] {U W : Type} {C : Matrix W U ℤ}

theorem fits {q : ℕ} (hq : 2 ≤ q) (hw : Fintype.card R + 13 ≤ w)
    (h : Space n q w N) (o : Fin N → Op R) (A : History o C) :
    ∃ M : Board n q (Key R N), Nonempty (Plays M C) := by
  obtain ⟨s,p,e,_,_,hn,⟨L⟩⟩ := h
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨f,hf⟩ := columns hw e
  let D : Tape R n s (q-2) N w p e := ⟨frame hn,L,f,o,hf⟩
  have he := D.realize A
  rwa [Nat.sub_add_cancel hq] at he
end Film
end
#print axioms Film.fits

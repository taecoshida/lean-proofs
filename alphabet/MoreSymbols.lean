import Present
import GExtend

/-! The extension and its inverse retain uniqueness over every additive group. -/
namespace GQ.Alphabet
open Pres
variable {p q R V D : ℕ} (h : p ≤ q)
  (M : Grid p (Fin D) → ℤ)

noncomputable def place (x : Cell M) : Cell (pad h M) :=
  ⟨embedGrid h x.val,by rw [pad_apply]; exact x.property⟩

theorem injective : Function.Injective (place h M) := fun _ _ he =>
  Subtype.ext (embed_inj h (congrArg Subtype.val he))

theorem extend {G : Type} [AddCommGroup G] {g : Grid p (Fin D) → G}
    (hs : Q4.Supported M g) : Q4.Supported (pad h M) (pad h g) := by
  intro y hy
  by_cases e : y ∈ Set.range (embedGrid h)
  · obtain ⟨x,rfl⟩ := e
    rw [pad_apply] at hy ⊢
    exact hs _ hy
  · exact pad_off h _ e

theorem restrict {G : Type} [AddCommGroup G] {g : Grid q (Fin D) → G}
    (hl : Lines g) (hs : Q4.Supported (pad h M) g) :
    (Lines (g ∘ embedGrid h) ∧ Q4.Supported M (g ∘ embedGrid h)) ∧
      pad h (g ∘ embedGrid h) = g := by
  have off : ∀ y ∉ Set.range (embedGrid h), g y = 0 :=
    fun y hy => hs _ (pad_off h _ hy)
  refine ⟨⟨fun j x => (sum_on_face h g off j x).trans (hl _ _),?_⟩,?_⟩
  · exact fun x hx => hs _ (by rw [pad_apply,hx])
  · funext y
    by_cases e : y ∈ Set.range (embedGrid h)
    · obtain ⟨x,rfl⟩ := e
      rw [pad_apply]; rfl
    · exact (pad_off h _ e).trans (off y e).symm

theorem transfer {a : Fin R → Fin V → ℤ} (read : Fin V → Cell M)
    (H : Faithful a M read) : Faithful a (pad h M) (place h M ∘ read) := by
  intro G _ x
  have back (g : Grid q (Fin D) → G) (hl : Lines g) (hs : Q4.Supported (pad h M) g)
      (hg : (fun j => g ((place h M ∘ read) j).val) = x) :
      ∀ i, ∑ j, a i j • x j = 0 := by
    obtain ⟨⟨u,v⟩,_⟩ := restrict h M hl hs
    exact (H G x).2 _ u v hg
  refine ⟨⟨?_,?_⟩,back⟩
  · intro hx
    obtain ⟨g,⟨⟨hl,hs⟩,hg⟩,hu⟩ := (H G x).1.mp hx
    refine ⟨pad h g,⟨⟨pad_lines h hl,extend h M hs⟩,?_⟩,?_⟩
    · funext j
      exact (pad_apply h g (read j).val).trans (congrFun hg j)
    · rintro w ⟨⟨u,v⟩,e⟩
      obtain ⟨k,r⟩ := restrict h M u v
      exact r.symm.trans (congrArg (pad h) (hu _ ⟨k,e⟩))
  · rintro ⟨g,⟨⟨hl,hs⟩,hg⟩,_⟩
    exact back g hl hs hg
end GQ.Alphabet
#print axioms GQ.Alphabet.transfer

module
public import ShortTest
public import DigitCounts
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Short
open OB.Sites
variable {k h m : ℕ} (hk : 4 ≤ k+1)

open OB.Switch
variable (w : D k → Bool)

def switchCol (t : Fin 10) : Fin 10 :=
  match t with
  | 1 => 3
  | 3 => 1
  | 2 => 4
  | 4 => 2
  | 5 => 6
  | 6 => 5
  | j => j

theorem flip_chord (e : E k h) :
    (net hk).live (phi w (ends hk e).1) (phi w (ends hk e).2) := by
  rcases e with ⟨i,t⟩|⟨i,t⟩|p
  · cases hw : w i
    · refine ⟨.inl (i,t),?_⟩
      fin_cases t <;> simp [net,ends,de,touches,A,B,C,Zt,Dt,pub,phi,hw]
    refine ⟨.inl (i,switchCol t),?_⟩
    fin_cases t <;> simp [net,ends,de,touches,A,B,C,Zt,Dt,pub,phi,hw,switchCol]
  · refine ⟨.inr (.inl (i,t)),?_⟩
    fin_cases t <;> exact Or.inl ⟨rfl,rfl⟩
  exact ⟨.inr (.inr p),Or.inl ⟨rfl,rfl⟩⟩

theorem flip_back (x y : V k h) (hxy : (net hk).live (perm w x) (perm w y)) :
    (net hk).live x y := by
  obtain ⟨e,⟨he,hf⟩|⟨he,hf⟩⟩ := hxy
  · have he' : (ends hk e).1 = phi w x := he
    have hf' : (ends hk e).2 = phi w y := hf
    simpa only [he',hf',phi2] using flip_chord hk w e
  have he' : (ends hk e).1 = phi w y := he
  have hf' : (ends hk e).2 = phi w x := hf
  apply ((net hk).live_flip).mpr
  simpa only [he',hf',phi2] using flip_chord hk w e

theorem bit_perm (S : Finset (V k h)) (v : V k h) : bit (flip w S) (perm w v) = bit S v := by
  change bit (flip w S) (phi w v) = _
  simp [bit,mem_flip,phi2]

theorem inactive (x y : D k → Bool) (S : Finset (V k h)) :
    ∑ p : (net hk (h:=h)).Dead, present S ((net hk).fill (forms hk x false) (.inr p)) =
    ∑ p : (net hk (h:=h)).Dead, present (flip w S) ((net hk).fill (forms hk y false) (.inr p)) := by
  obtain ⟨σ,hσ⟩ := Edges.complement_perm (net hk (h:=h)) (perm w) rfl (flip_back hk w)
  apply Fintype.sum_equiv σ
  intro p
  simp only [Edges.fill,product]
  have hO : bit (flip w S) O = bit S O := fixed w S _
  rcases hσ p with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b,bit_perm,bit_perm,hO]
  rw [a,b,bit_perm,bit_perm,hO]
  ring

theorem external (S : Finset (V k h)) (v₁ v₂ v₃ : Public k h) :
    present S (.inl v₁,.inl v₂,.inl v₃) =
    present (flip w S) (.inl v₁,.inl v₂,.inl v₃) := by
  rw [product,product,fixed,fixed,fixed]

theorem other (S : Finset (V k h)) (x y : D k → Bool)
    (r : (Fin k × Fin 5) ⊕ ((D k × Bool) ⊕ (Fin k ⊕ (Fin h ⊕ Bool)))) :
    present S (forms hk x false (.inr r)) =
      present (flip w S) (forms hk y false (.inr r)) := by
  have ep (i : Fin (h+1)) : ∃ p, (endpt i : V k h) = .inl p := by
    cases i using Fin.cases with
    | zero => exact ⟨_,rfl⟩
    | succ i => simp [endpt,pad,pub]
  rcases r with ⟨i,j⟩|⟨i,b⟩|i|i|b
  · fin_cases j <;> exact external w S _ _ _
  · cases b <;> exact external w S _ _ _
  · exact external w S _ _ _
  · obtain ⟨p,hp⟩ := ep i.succ
    obtain ⟨q,hq⟩ := ep i.castSucc
    simp only [forms,hp,hq]
    exact external w S _ _ _
  cases b
  · exact external w S _ _ _
  obtain ⟨p,hp⟩ := ep (Fin.last h)
  simp only [forms,hp,Bool.false_eq_true,↓reduceIte]
  exact external w S _ _ _

end OB.Rim.Short
end
#print axioms OB.Rim.Short.inactive
#print axioms OB.Rim.Short.other

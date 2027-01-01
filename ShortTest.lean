module
public import ClosingValue
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Short
open OB.Sites
variable {k h m : ℕ} (hk : 4 ≤ k+1)

theorem covers (x : D k → Bool) (v : V k h) :
    ∃ t : F k h, v ∈ vertices (forms hk x false t) ∧ witness t := by
  rcases v with (o|p)|⟨i,r⟩
  · cases o
    · exact ⟨digit 0 8,mem_insert_self _ _,private_root _⟩
    exact ⟨read 0,mem_insert_self _ _,public_c _⟩
  · rcases p with i|i|i|i
    · exact ⟨read i,mem_insert_of_mem (mem_insert_self _ _),public_c _⟩
    · exact ⟨move i,mem_insert_of_mem (mem_insert_self _ _),public_d _⟩
    · obtain ⟨j,rfl⟩ := (Sites.rot hk 3).surjective i
      exact ⟨move j,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),public_d _⟩
    refine ⟨extra i,?_,padding _⟩
    simp [vertices,extra,forms,endpt,pad]
  cases r
  · exact ⟨digit i 5,mem_insert_self _ _,private_ab _⟩
  exact ⟨digit i 5,mem_insert_of_mem (mem_insert_self _ _),private_ab _⟩

scoped instance vOrder : LinearOrder (V k h) :=
  let r := LinearOrder.lift' (Fintype.equivFin (V k h)) (Fintype.equivFin _).injective
  { r with
    toDecidableEq := inferInstanceAs (DecidableEq (V k h))
    compare := fun a b => @compareOfLessAndEq _ a b r.toLT (r.toDecidableLT a b) (inferInstanceAs (DecidableEq (V k h)))
    compare_eq_compareOfLessAndEq := fun _ _ => rfl }

theorem checked (hm : m < 2^(k+1)) :
    (net hk (h:=h)).Checked (forms hk (bits m) false) (forms hk (bits m) true) lock m where
  same := unchanged hk _
  vanish H _ g hs he := forced hk _ g hs he
  amount g hs he := by
    rw [compute hk g hm hs _ main_row.1 he,main_row.2]
    simp [unit]
  cover v := by
    obtain ⟨t,hv,hn,hp,hs⟩ := covers hk (bits m) v
    refine ⟨t,hv,Or.inr ⟨hn,fun g hg he => ?_⟩⟩
    rw [compute hk g hm hg _ hp he,show unit t lock = 0 from ite_eq_right hn,mul_zero,zero_add]
    exact hs

scoped instance (priority := high) deadF {U J : Type} [Fintype U] [LinearOrder U]
    {o : U} (b : Edges J o) : Fintype b.Dead := inferInstance

scoped instance (priority := high) deadEq {U J : Type} [LinearOrder U]
    {o : U} (b : Edges J o) : DecidableEq b.Dead := inferInstance

abbrev Index (h : ℕ) := (net hk (h:=h)).Index (F k h)

def arrangement (m : ℕ) := (net hk (h:=h)).fill (forms hk (bits m) false)

set_option maxHeartbeats 600000 in
def system (h : ℕ) (hm : m < 2^(k+1)) : Seal (arrangement hk (h:=h) m) m :=
  Edges.certify (net hk (h:=h)) (forms hk (bits m) false) (forms hk (bits m) true) lock m (checked hk hm) (Fintype.equivOfCardEq size)

def tree (h : ℕ) (hp : 0 < m) (hm : m < 2^(k+1)) : Complex (V k h) (Index hk h) :=
  realizeRaw _ ((system hk h hm).independent hp)

def cut (h : ℕ) (hp : 0 < m) (hm : m < 2^(k+1)) :
    Cut (tree hk h hp hm) (fun _ : Unit => m) := (system hk h hm).close hp

theorem tree_result (h : ℕ) (hp : 0 < m) (hm : m < 2^(k+1)) :
    (tree hk h hp hm).Tree ∧ Nonempty ((tree hk h hp hm).H univ ≃+ ZMod m) ∧
    ∀ S, S ≠ univ → Module.IsTorsionFree ℤ ((tree hk h hp hm).H S) :=
  ⟨(cut hk h hp hm).tree (fun _ => hp),
    ⟨(cut hk h hp hm).homology.trans (AddEquiv.piUnique (fun _ : Unit => ZMod m))⟩,
    fun _ e => Complex.free_card _ ((cut hk h hp hm).detect ((system hk h hm).readable hp)) e⟩

end OB.Rim.Short
end
#print axioms OB.Rim.Short.checked
#print axioms OB.Rim.Short.tree_result

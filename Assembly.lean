module
public import Cut
@[expose] public section

noncomputable section
namespace OB
open Finset Module
variable {I J V T : Type}
abbrev ProdC (d : I → ℕ) := (i : I) → ZMod (d i)

/-- A finite common array of cyclic slots, padded with trivial factors. -/
theorem pad {K : Type} (e : I ↪ K) (d : I → ℕ) (pos : ∀ i, 0 < d i) :
    ∃ w : K → ℕ, (∀ i, 0 < w i) ∧ Nonempty (ProdC w ≃+ ProdC d) := by
  classical
  let w : K → ℕ := fun k => if h : ∃ i, e i = k then d h.choose else 1
  have hw : ∀ i, w (e i) = d i := by
    intro i
    have p : ∃ j, e j = e i := ⟨i,rfl⟩
    simp only [w, dite_eq_left p,e.injective p.choose_spec]
  refine ⟨w,?_,?_⟩
  · intro k
    unfold w
    split
    · exact pos _
    · exact Nat.one_pos
  let a : ∀ i, ZMod (w (e i)) ≃+ ZMod (d i) := fun i => by rw [hw]
  let f : ProdC w →+ ProdC d := {
    toFun x := fun i => a i (x (e i))
    map_zero' := by funext i; exact map_zero (a i)
    map_add' x y := by funext i; exact map_add (a i) _ _ }
  refine ⟨AddEquiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y h
    funext k
    by_cases p : ∃ i, e i = k
    · obtain ⟨i,rfl⟩ := p
      exact (a i).injective (congrFun h i)
    · exact (ZMod.subsingleton_iff.mpr (show w k = 1 by simp [w,p])).elim _ _
  · intro x
    let g := fun (k : K) (i : I) (h : e i = k) =>
      (h ▸ ((a i).symm (x i)) : ZMod (w k))
    refine ⟨fun k => if h : ∃ i, e i = k then g k h.choose h.choose_spec else 0,?_⟩
    funext i
    let p : ∃ j, e j = e i := ⟨i,rfl⟩
    have hg : ∀ (j : I) (h : e j = e i), a i (g (e i) j h) = x i := by
      intro j h
      obtain rfl := e.injective h
      exact (a j).apply_symm_apply _
    change a i (if h : ∃ j, e j = e i then g _ h.choose h.choose_spec else 0) = _
    rw [dite_eq_left p]
    apply hg

theorem rectangular [Fintype J] (G : J → Type) [∀ j, AddCommGroup (G j)]
    [∀ j, Finite (G j)] :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (k : ℕ) (d : J → K → ℕ),
    2 ≤ k ∧ (∀ j i, 0 < d j i ∧ d j i < 2^k) ∧
    ∀ j, Nonempty (ProdC (d j) ≃+ G j) := by
  classical
  choose A fa p hp n he using fun j => AddCommGroup.equiv_directSum_zmod_of_finite (G j)
  let _ : ∀ j, Fintype (A j) := fa
  let K := Option (Σ j, A j)
  let e (j : J) : A j ↪ K := ⟨fun a => some ⟨j,a⟩,by
    intro a b h; exact eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2⟩
  choose d hd h using fun j => pad (e j) (fun i => p j i ^ n j i)
    (fun i => pow_pos (hp j i).pos _)
  let b := univ.sup (fun j => (univ : Finset K).sup (d j))
  refine ⟨K,inferInstance,inferInstance,b+2,d,by omega,?_,?_⟩
  · intro j i
    have hm : d j i ≤ b :=
      le_trans (le_sup (f := d j) (mem_univ i))
        (le_sup (f := fun j => (univ : Finset K).sup (d j)) (mem_univ j))
    exact ⟨hd j i,lt_of_le_of_lt (by omega : d j i ≤ b+2) Nat.lt_two_pow_self⟩
  · intro j
    exact ⟨(h j).some.trans ((DirectSum.addEquivProd _).symm.trans (he j).some.symm)⟩

/-- The conclusion includes every card, its group and the size-preserving bijection. -/
def Realizes (n : ℕ) (G : J → Type) [∀ j, AddCommGroup (G j)] :=
  ∃ (V T : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype T)
    (X : J → Complex V T), Fintype.card V = n ∧ 3 ≤ n ∧
    (∀ j, (X j).Tree) ∧
    (∀ j, Nonempty ((X j).H univ ≃+ G j)) ∧
    (∀ j (S : Finset V), S ≠ univ → Module.IsTorsionFree ℤ ((X j).H S)) ∧
    ∀ j l, Deck (X j) (X l)

def Layout (n : ℕ) (d : J → I → ℕ) :=
  ∃ (V T : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype T)
    (X : J → Complex V T) (F : ∀ j, Cut (X j) (d j)), Fintype.card V = n ∧ 3 ≤ n ∧
    (∀ j, (F j).Readable) ∧ ∀ j l, Match (X j) (X l)

theorem realize [Fintype I] {n : ℕ} {d : J → I → ℕ}
    (pos : ∀ j i, 0 < d j i) (h : Layout n d) (G : J → Type) [∀ j, AddCommGroup (G j)]
    (e : ∀ j, Nonempty (ProdC (d j) ≃+ G j)) : Realizes n G := by
  obtain ⟨V,T,fv,dv,ft,X,F,hv,hn,r,m⟩ := h
  exact ⟨V,T,fv,dv,ft,X,hv,hn,fun j => (F j).tree (pos j),
    fun j => ⟨(F j).homology.trans (e j).some⟩,
    fun j _ hs => (X j).free_card ((F j).detect (r j)) hs,
    fun i j => deck_of_match ((F i).indep (pos i)) ((F j).indep (pos j))
      ((F i).detect (r i)) ((F j).detect (r j)) (m i j)⟩

def VSix := ∀ (J I : Type) [Fintype J] [Fintype I] [Nonempty I] (k : ℕ) (d : J → I → ℕ),
    2 ≤ k → (∀ j i, 0 < d j i ∧ d j i < 2^k) →
    Layout (1 + Fintype.card I + 14 * (Fintype.card I * k) +
      12 * Fintype.card I * (Fintype.card I - 1)) d

theorem V_from_layout (hv : VSix) [Fintype J] (G : J → Type)
    [∀ j, AddCommGroup (G j)] [∀ j, Finite (G j)] : ∃ n, Realizes n G := by
  obtain ⟨K,fk,ne,k,d,hk,hd,e⟩ := rectangular G
  exact ⟨_,realize (fun j i => (hd j i).1) (hv J K k d hk hd) G e⟩

def UShort := ∀ (n k : ℕ), 4 ≤ k → 5*k+2 ≤ n →
    Layout n (fun j : Fin (2^k - 1) => fun _ : Unit => j.val + 1)

def Many (n b : ℕ) := ∃ (G : Fin b → Type) (_ : ∀ i, AddCommGroup (G i)),
    Realizes n G ∧ ∀ i j, Nonempty (G i ≃+ G j) → i = j

theorem exponential_from_layout (hu : UShort) (n : ℕ) (hn : 22 ≤ n) :
    Many n (2^((n-2)/5)-1) := by
  let k := (n-2)/5
  let G := fun i : Fin (2^k-1) => ZMod (i.val+1)
  have h := hu n k (by unfold k; omega) (by unfold k; omega)
  refine ⟨G,inferInstance,realize (fun _ _ => Nat.succ_pos _) h G
    (fun i => ⟨AddEquiv.piUnique (fun _ : Unit => G i)⟩),?_⟩
  rintro i j ⟨e⟩
  have hc : Fintype.card (ZMod (i.val+1)) = Fintype.card (ZMod (j.val+1)) :=
    Fintype.card_congr e.toEquiv
  rw [ZMod.card,ZMod.card] at hc
  exact Fin.ext (Nat.succ.inj hc)

theorem unbounded_from_layout (hu : UShort) (m : ℕ) :
    ∃ n b, m ≤ b ∧ Many n b := by
  have h := exponential_from_layout hu (5*(m+4)+2) (by omega)
  refine ⟨_,_,?_,h⟩
  rw [show (5*(m+4)+2-2)/5 = m+4 by omega]
  have := Nat.lt_two_pow_self (n := m+4)
  omega
end OB

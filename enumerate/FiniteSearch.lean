import PHYSICS_NOGO_C01_LEAN_R1_TREE
/-! Constructive search for a first witness in a list or an enumeration. -/
namespace KSProbe.Search
variable {A : Type*}

/-- The sole constructor carries only a proof. The recursion can return data. -/
inductive Stops (p : ℕ → Prop) : ℕ → Prop where
  | step (n) : (¬p n → Stops p (n+1)) → Stops p n

theorem stops {p : ℕ → Prop} (ex : ∃ i, p i) : Stops p 0 := by
  obtain ⟨i,h⟩ := ex
  suffices ∀ j n : ℕ, p (n+j) → Stops p n from this i 0 (by rw [Nat.zero_add]; exact h)
  intro j
  induction j with
  | zero => exact fun n hn => .step _ (fun h' => False.elim (h' hn))
  | succ j ih =>
    intro n hn
    refine .step _ (fun _ => ih (n+1) ?_)
    rw [Nat.add_right_comm]
    exact hn

noncomputable def leastFrom (p : ℕ → Prop) [DecidablePred p] (n : ℕ) (h : Stops p n) :
    {i : ℕ // p i ∧ ∀ j, n ≤ j → j < i → ¬p j} :=
  Stops.rec (motive := fun n _ => {i : ℕ // p i ∧ ∀ j, n ≤ j → j < i → ¬p j})
    (fun k _ ih => if hk : p k then
      ⟨k,hk,fun _ h₁ h₂ => False.elim (Nat.not_le_of_lt h₂ h₁)⟩
    else
      let i := ih hk
      ⟨i.1,i.2.1,fun j h₁ h₂ => by
        cases Nat.eq_or_lt_of_le h₁ with
        | inl h => exact h ▸ hk
        | inr h => exact i.2.2 j h h₂⟩) h

noncomputable def earliest (p : ℕ → Prop) [DecidablePred p] (h : ∃ i, p i) :=
  leastFrom p 0 (stops h)

def first (p : A → Prop) [DecidablePred p] (fallback : A) : List A → A
  | [] => fallback
  | x :: xs => if p x then x else first p fallback xs

theorem first_ok (p : A → Prop) [DecidablePred p] (fallback : A)
    (l : List A) (h : ∃ x ∈ l, p x) : p (first p fallback l) := by
  induction l with
  | nil => obtain ⟨x,hx,_⟩ := h; cases hx
  | cons x xs ih =>
    rw [first]
    split
    · assumption
    · rename_i hn
      obtain ⟨y,hy,hp⟩ := h
      cases hy with
      | head => exact False.elim (hn hp)
      | tail _ ht => exact ih ⟨y,ht,hp⟩

variable [DecidableEq A]
def setBit (x : A) (b : Bool) (f : A → Bool) : A → Bool :=
  fun y => if y = x then b else f y

def assignments : List A → List (A → Bool)
  | [] => [fun _ => false]
  | x :: xs =>
    let l := assignments xs
    l.map (setBit x false) ++ l.map (setBit x true)

theorem complete (xs : List A) (f : A → Bool) :
    ∃ g ∈ assignments xs, ∀ x ∈ xs, g x = f x := by
  induction xs with
  | nil => exact ⟨_,List.Mem.head _,fun _ h => nomatch h⟩
  | cons x xs ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨setBit x (f x) g,?_,?_⟩
    · rw [assignments]
      cases f x with
      | false => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨g,hg,rfl⟩))
      | true => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨g,hg,rfl⟩))
    · intro y hy
      unfold setBit
      split
      · rename_i h; exact congrArg f h.symm
      · rename_i h; exact he y ((List.mem_cons.mp hy).resolve_left h)

def pick (xs : List A) (p : (A → Bool) → Prop) [DecidablePred p] :=
  first p (fun _ => false) (assignments xs)

theorem pick_ok (xs : List A) (p : (A → Bool) → Prop) [DecidablePred p]
    (locality : ∀ f g, (∀ x ∈ xs, g x = f x) → p f → p g) (ex : ∃ f, p f) :
    p (pick xs p) := by
  obtain ⟨f,hf⟩ := ex
  obtain ⟨g,hg,he⟩ := complete xs f
  exact first_ok p _ _ ⟨g,hg,locality f g he hf⟩
end KSProbe.Search
#print axioms KSProbe.Search.earliest
#print axioms KSProbe.Search.first_ok
#print axioms KSProbe.Search.complete
#print axioms KSProbe.Search.pick_ok

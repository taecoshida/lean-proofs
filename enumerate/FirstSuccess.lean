import CosetRules
/-! First means that every preceding assignment failed the same test. -/
namespace KSProbe.Search
variable {A : Type*}

theorem prefix_rejected (p : A → Prop) [DecidablePred p] (fallback : A)
    (l : List A) (h : ∃ x ∈ l, p x) :
    ∃ a b : List A, l = a ++ (first p fallback l :: b) ∧
      (∀ x ∈ a, ¬p x) ∧ p (first p fallback l) := by
  induction l with
  | nil => obtain ⟨x,hx,_⟩ := h; cases hx
  | cons x xs ih =>
    by_cases hx : p x
    · rw [first,ite_eq_left hx]
      exact ⟨[],xs,rfl,(fun _ he => nomatch he),hx⟩
    · obtain ⟨z,hz,hp⟩ := h
      have ht : z ∈ xs := (List.mem_cons.mp hz).resolve_left (fun he => hx (he ▸ hp))
      obtain ⟨a,b,he,hn,hf⟩ := ih ⟨z,ht,hp⟩
      rw [first,ite_eq_right hx]
      refine ⟨x :: a,b,congrArg (List.cons x) he,?_,hf⟩
      intro y hy
      cases hy with
      | head => exact hx
      | tail _ hi => exact hn y hi

theorem first_assignment [DecidableEq A] (xs : List A)
    (p : (A → Bool) → Prop) [DecidablePred p]
    (locality : ∀ f g, (∀ x ∈ xs, g x = f x) → p f → p g) (ex : ∃ f, p f) :
    ∃ a b, assignments xs = a ++ (pick xs p :: b) ∧ (∀ f ∈ a, ¬p f) ∧ p (pick xs p) := by
  obtain ⟨f,hf⟩ := ex
  obtain ⟨g,hg,he⟩ := complete xs f
  exact prefix_rejected p _ _ ⟨g,hg,locality f g he hf⟩
end KSProbe.Search
#print axioms KSProbe.Search.prefix_rejected
#print axioms KSProbe.Search.first_assignment
#print axioms KSProbe.T1Statement

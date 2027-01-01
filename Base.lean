module
public import HomotopyTypes.Homology
public import Recurrence
@[expose] public section

open Finset HomotopyTypes
namespace N
abbrev V := Fin 40
abbrev Edge := V × V
abbrev Pair := ℤ × ℤ
def pr (s x : Bool) : Edge :=
  match s,x with
  | false,false => (0,1)
  | false,true => (2,3)
  | true,false => (4,5)
  | true,true => (6,7)
-- Copy via the edge between the first vertex of y and last of x.
def crossE (s : Bool) : Edge := ((pr s false).1,(pr s true).2)
def Tri (f : Edge → Pair) (a b c : V) : Prop :=
  a < b ∧ b < c ∧ f (a,c) = f (a,b) + f (b,c)
instance (f : Edge → Pair) (a b c : V) : Decidable (Tri f a b c) := by unfold Tri; infer_instance
structure Gate where
  a : V
  b : V
  c : V
  p : Edge
def ready (s : Bool) (f : Edge → Pair) (l : List Gate) (e : Edge) :=
  e = pr s false ∨ e = pr s true ∨ f e = 0 ∨ e ∈ l.map Gate.p
instance (s f l e) : Decidable (ready s f l e) := by unfold ready; infer_instance
def ok (s : Bool) (f : Edge → Pair) (l : List Gate) (g : Gate) :=
  let a := g.a
  let b := g.b
  let c := g.c
  Tri f a b c ∧ g.p ∈ [(a,b),(a,c),(b,c)] ∧
  (∀ e ∈ [(a,b),(a,c),(b,c)], e = g.p ∨ ready s f l e)
instance (s f l g) : Decidable (ok s f l g) := by unfold ok; dsimp only; infer_instance
def checks (s : Bool) (f : Edge → Pair) : List Gate → Bool
| [] => true
| g::gs => decide (ok s f gs g) && checks s f gs
def lin (p : Pair) (y x : ℤ) := p.1*y + p.2*x
def portVal (d x : Bool) : Pair :=
  if x then (if d then 1 else 0,32) else (8,0)
def unitVal (x : Bool) : Pair := if x then (0,1) else (1,0)
def extra (_s : Bool) : V := 8
structure Table (s d : Bool) where
  f : Edge → Pair
  l : List Gate
  checked : checks s f l = true
  covered : ∀ e, f e ≠ 0 → ready s f l e
  ordered : ∀ e, f e ≠ 0 → e.1 < e.2
  input : ∀ x, f (pr s x) = unitVal x
  output : ∀ x, f (pr (!s) x) = portVal d x
  copy : f (crossE s) = (1,0)
  off : f ((pr s false).1,(pr s true).1) = 0
  kill : f ((pr s true).1,extra s) = 0 ∧ f ((pr s true).2,extra s) = 0
theorem forward {s d} (T : Table s d) {H : Type} [AddCommGroup H] (g : Edge → H)
    (zero : ∀ e, T.f e = 0 → g e = 0)
    (init : ∀ x, g (pr s x) = 0)
    (tri : ∀ a b c, Tri T.f a b c → g (a,c) = g (a,b) + g (b,c)) : ∀ e, g e = 0 := by
  suffices ∀ l, checks s T.f l = true → ∀ e, ready s T.f l e → g e = 0 by
    intro e
    by_cases h : T.f e = 0
    · exact zero e h
    exact this _ T.checked _ (T.covered e h)
  intro l
  induction l with
  | nil =>
    intro h e he
    rcases he with rfl|rfl|w|w
    · exact init _
    · exact init _
    · exact zero _ w
    · simp at w
  | cons t l ih =>
    intro h e he
    simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at h
    have hi := ih h.2
    rcases he with rfl|rfl|w|w
    · exact init _
    · exact init _
    · exact zero _ w
    simp only [List.map_cons,List.mem_cons] at w
    rcases w with rfl|w
    · obtain ⟨a,b,c,p⟩ := t
      obtain ⟨ht,hp,hr⟩ := h.1
      have eq := tri a b c ht
      obtain ⟨hab,hbc,_⟩ := ht
      change a < b at hab
      change b < c at hbc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      have hab' := hr (a,b) (by simp)
      have hac' := hr (a,c) (by simp)
      have hbc' := hr (b,c) (by simp)
      rcases hp with rfl|rfl|rfl
      · have ac := hi _ (hac'.resolve_left (by simp [hab.ne,hbc.ne,hab.ne',hbc.ne']))
        have bc := hi _ (hbc'.resolve_left (by simp [hab.ne,hbc.ne,hab.ne',hbc.ne']))
        simpa [ac,bc] using eq.symm
      · rw [eq,hi _ (hab'.resolve_left (by simp [hab.ne,hbc.ne,hab.ne',hbc.ne'])),hi _ (hbc'.resolve_left (by simp [hab.ne,hbc.ne,hab.ne',hbc.ne'])),add_zero]
      · have ab := hi _ (hab'.resolve_left (by simp [hab.ne,hbc.ne,hab.ne',hbc.ne']))
        have ac := hi _ (hac'.resolve_left (by simp [hab.ne,hbc.ne,hab.ne',hbc.ne']))
        simpa [ab,ac] using eq.symm
    · exact hi _ (Or.inr (Or.inr (Or.inr w)))
def tab : List (Edge × Pair) → Edge → Pair
| [], _ => 0
| (p,u)::l, e => if e = p then u else tab l e
theorem cover {s : Bool} (l : List Gate) (z : List (Edge × Pair))
    (hv : z.all (fun w => decide (w.1.1 < w.1.2 ∧ (w.1 = pr s false ∨ w.1 = pr s true ∨ w.1 ∈ l.map Gate.p))) = true)
    (e : Edge) (ne : tab z e ≠ 0) : e.1 < e.2 ∧ (e = pr s false ∨ e = pr s true ∨ e ∈ l.map Gate.p) := by
  induction z with
  | nil => exact (ne rfl).elim
  | cons w z ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hv
    by_cases he : e = w.1
    · exact he.symm ▸ hv.1
    · exact ih hv.2 (by simpa [tab,he] using ne)
end N

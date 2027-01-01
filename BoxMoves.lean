module
public import Forcing
public import Radial
@[expose] public section

/-! The permission is the actual open-path test with one pin. The
configuration is closed off the enumerated set, so paths cannot exit. -/
open PinnedSource
open scoped Classical
namespace Ordered
noncomputable section
variable {n d : ℕ} {U : Type}

def field (e : Fin n ↪ Site d) (x : State n Bool U) : Config d :=
  fun z => if h : ∃ i, e i = z then x.1 h.choose else false

theorem field_at (e : Fin n ↪ Site d) (x : State n Bool U) (i) :
    field e x (e i) = x.1 i := by
  have he : ∃ j, e j = e i := ⟨i,rfl⟩
  simp only [field,dite_eq_left he,e.injective he.choose_spec]

theorem closed_exterior (e : Fin n ↪ Site d) (x : State n Bool U) (i) {z : Site d}
    (hz : z ∉ Set.range e) (hne : z ≠ 0) :
    closedAt {0} (e i) (field e x) z = false := by
  have hi : z ≠ e i := fun he => hz ⟨_,he.symm⟩
  have hn : ¬∃ j, e j = z := hz
  simp [closedAt,Function.update_of_ne hi,pin,hne,field,hn]

def grant (e : Fin n ↪ Site d) (i : Fin n) : Obs n Bool U :=
  fun x => permission {0} (e i) (field e x)

theorem independent (e : Fin n ↪ Site d) (i : Fin n) :
    blind i (grant (U:=U) e i) := by
  intro x b
  have he : closedAt {0} (e i) (field e (change x i b)) =
      closedAt {0} (e i) (field e x) := by
    funext z
    by_cases hz : z = e i
    · simp [closedAt,hz]
    rw [closedAt,closedAt,Function.update_of_ne hz,Function.update_of_ne hz]
    have hh : field e (change x i b) z = field e x z := by
      by_cases hm : ∃ j, e j = z
      · obtain ⟨j,rfl⟩ := hm
        rw [field_at,field_at]
        exact Function.update_of_ne (β:=fun _ => Bool) (fun h => hz (congrArg e h)) b x.1
      simp [field,hm]
    simp only [pin,hh]
  have ht : allowed {0} (e i) (field e (change x i b)) ↔ allowed {0} (e i) (field e x) := by
    unfold allowed
    rw [he]
  simp only [grant,permission,ht]

theorem enable {e : Fin n ↪ Site d} (h : connectedOrder e)
    (i : Fin n) (x : State n Bool U) (hx : ∀ j, j < i → x.1 j = true) :
    allowed {0} (e i) (field e x) := by
  let η := closedAt {0} (e i) (field e x)
  have start : 0 ∈ cluster η 0 :=
    ⟨0,rfl,by simp [η,closedAt,Ne.symm (h.1 i),pin]⟩
  have step (y z) (hy : y ∈ cluster η 0) (hn : z ∈ nbr y) (hz : η z = true) :
      z ∈ cluster η 0 := by
    obtain ⟨k,hk⟩ := hy
    exact ⟨k+1,⟨y,hk,hn⟩,hz⟩
  have key : ∀ t : ℕ, ∀ j : Fin n, j.val < t → j < i → e j ∈ cluster η 0 := by
    intro t
    induction t with
    | zero => intro j hj; omega
    | succ t ih =>
      intro j hj hji
      have op : η (e j) = true := by
        simp [η,closedAt,e.injective.ne hji.ne,pin,h.1 j,field_at,hx _ hji]
      rcases h.2 j with ho|⟨k,hk,hn⟩
      · exact step _ _ start ho op
      exact step _ _ (ih k (by omega) (hk.trans hji)) hn op
  refine ⟨0,by simp,?_⟩
  rcases h.2 i with ho|⟨k,hk,hn⟩
  · exact ⟨_,start,ho⟩
  exact ⟨_,key n k k.isLt hk,hn⟩

theorem allowed_order {e : Fin n ↪ Site d} (h : connectedOrder e) :
    legal (grant (U:=U) e) := by
  refine ⟨fun i x => ?_,independent e,fun i x hx => ?_⟩
  · unfold grant permission
    split <;> simp
  · exact ite_eq_left (enable h i x hx)

end
end Ordered
#print axioms Ordered.closed_exterior
#print axioms Ordered.allowed_order

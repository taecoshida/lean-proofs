import FirstColor
/-! Read the color at the first fixed vertex of a given enumeration. -/
namespace KSProbe.Search
variable {G V : Type*} [Group G] [MulAction G V]

structure Cover (G V : Type*) [Group G] [MulAction G V] where
  vertex : ℕ → V
  one : ∀ r : G, IsInvol r → ∃ n, r • vertex n = vertex n
  two : ∀ r s : G, IsInvol r → IsInvol s → r ≠ s → r*s = s*r →
    ∃ v : V, r ∈ St G v ∧ s ∈ St G v

variable [DecidableEq G] [DecidableEq V] (d : Frame G V) (c : Cover G V)
noncomputable section

noncomputable def read (d : Frame G V) (c : Cover G V) (r : G) : Bool :=
  if h : r ≠ 1 ∧ r * r = 1 then
    let i := earliest (fun n => r • c.vertex n = c.vertex n) (c.one r h)
    d.color (c.vertex i.val) r
  else false

theorem read_eq (r : G) (hr : IsInvol r) (v : V) (hv : r ∈ St G v) :
    read d c r = d.color v r := by
  rw [read,dite_eq_left (show r ≠ 1 ∧ r * r = 1 from hr)]
  let i := earliest (fun n => r • c.vertex n = c.vertex n) (c.one r hr)
  exact d.agree (c.vertex i.val) v r ⟨i.property.1,hv⟩ hr

theorem global (d : Frame G V) (c : Cover G V) : IsKS (⊤ : Subgroup G) (read d c) := by
  intro r s _ _ hr hs ne comm
  obtain ⟨v,rv,sv⟩ := c.two r s hr hs ne comm
  rw [read_eq d c r hr v rv,read_eq d c s hs v sv,
    read_eq d c (r*s) (hr.mul hs ne comm) v ((St G v).mul_mem rv sv)]
  exact (d.main v).1 r s rv sv hr hs ne comm
end
end KSProbe.Search
#print axioms KSProbe.Search.read_eq
#print axioms KSProbe.Search.global

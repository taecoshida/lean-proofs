import FirstFixed
/-! Enumerate each orbit and use the first representative at each vertex. -/
namespace KSProbe.Search
variable {G V : Type*} [Group G] [MulAction G V]

def translate {v : V} (t : Table G v) (g : G) : Table G (g • v) where
  keys := t.keys.map (fun r => g * r * g⁻¹)
  spec r := by
    rw [List.mem_map]
    constructor
    · rintro ⟨s,hs,rfl⟩
      obtain ⟨hv,hi⟩ := (t.spec s).mp hs
      refine ⟨?_,hi.conj _⟩
      change (g*s*g⁻¹) • g • v = g • v
      rw [mul_smul,inv_smul_smul,mul_smul,show s • v = v from hv]
    · rintro ⟨hv,hi⟩
      refine ⟨g⁻¹*r*g,(t.spec _).mpr ⟨?_,?_⟩,?_⟩
      · change (g⁻¹*r*g) • v = v
        rw [mul_smul,mul_smul,show r • g • v = g • v from hv,inv_smul_smul]
      · have h := hi.conj g⁻¹
        rw [inv_inv] at h
        exact h
      · rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_assoc,mul_inv_cancel,mul_one]

structure Orbits (G V : Type*) [Group G] [MulAction G V] where
  base : Bool → V
  table : ∀ b, Table G (base b)
  listing : ℕ → G × Bool
  onto : ∀ v : V, ∃ i, (listing i).1 • base (listing i).2 = v

namespace Orbits
variable (o : Orbits G V)
def vertex (i : ℕ) := (o.listing i).1 • o.base (o.listing i).2

variable [DecidableEq V]
noncomputable def tableAt (v : V) : Table G v :=
  let i := earliest (fun n => o.vertex n = v) (o.onto v)
  let h : o.vertex i.val = v := i.property.1
  h ▸ (show Table G (o.vertex i.val) from
    translate (o.table (o.listing i.val).2) (o.listing i.val).1)

omit [DecidableEq V] in
theorem witness (R : V → V → Prop) (v : V)
    (h : ∃ w, R v w) : ∃ i, R v (o.vertex i) := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨i,hi⟩ := o.onto w
  exact ⟨i,by rw [vertex,hi]; exact hw⟩

noncomputable def predecessor (R : V → V → Prop) [DecidableRel R] (v : V)
    (h : ∃ w, R v w) : V :=
  o.vertex (earliest (fun i => R v (o.vertex i)) (o.witness R v h)).val

omit [DecidableEq V] in
theorem pred_ok (R : V → V → Prop) [DecidableRel R] (v : V)
    (h : ∃ w, R v w) : R v (o.predecessor R v h) :=
  (earliest (fun i => R v (o.vertex i)) (o.witness R v h)).property.1
end Orbits
end KSProbe.Search
#print axioms KSProbe.Search.translate
#print axioms KSProbe.Search.Orbits.tableAt
#print axioms KSProbe.Search.Orbits.pred_ok

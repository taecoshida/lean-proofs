import FiniteSearch
/-! A finite search for the first compatible coloring. The list may have repeated entries. -/
namespace KSProbe.Search
variable {G V : Type*} [Group G] [MulAction G V]

abbrev St (G : Type*) [Group G] {V : Type*} [MulAction G V] (v : V) :=
  MulAction.stabilizer G v

structure Table (G : Type*) [Group G] {V : Type*} [MulAction G V] (v : V) where
  keys : List G
  spec : ∀ r, r ∈ keys ↔ r ∈ St G v ∧ IsInvol r

variable {v : V} (t : Table G v)

abbrev localTest (f : G → Bool) : Prop :=
  ∀ r ∈ t.keys, ∀ s ∈ t.keys, r ≠ s → r * s = s * r →
    (f r).toNat + (f s).toNat + (f (r * s)).toNat = 1

theorem local_iff (f : G → Bool) : localTest t f ↔ IsKS (St G v) f := by
  constructor
  · intro h r s hr hs ir is'
    exact h r ((t.spec r).mpr ⟨hr,ir⟩) s ((t.spec s).mpr ⟨hs,is'⟩)
  · intro h r hr s hs
    obtain ⟨hr',ir⟩ := (t.spec r).mp hr
    obtain ⟨hs',is'⟩ := (t.spec s).mp hs
    exact h r s hr' hs' ir is'

theorem valid_on (f g : G → Bool) (he : ∀ r ∈ t.keys, g r = f r)
    (hf : IsKS (St G v) f) : IsKS (St G v) g := by
  intro r s hr hs ir is' ne comm
  rw [he r ((t.spec r).mpr ⟨hr,ir⟩),he s ((t.spec s).mpr ⟨hs,is'⟩),
    he (r*s) ((t.spec _).mpr ⟨(St G v).mul_mem hr hs,ir.mul is' ne comm⟩)]
  exact hf _ _ hr hs ir is' ne comm

variable [DecidableEq G] [DecidableEq V]

omit [DecidableEq V] in
def testKS (t : Table G v) (f : G → Bool) : Decidable (IsKS (St G v) f) :=
  decidable_of_iff (localTest t f) (local_iff t f)

def testEdge (w : V) (f g : G → Bool) : Decidable (AgreeOn (edgeGroup G w v) f g) :=
  decidable_of_iff (∀ r ∈ t.keys, r • w = w → f r = g r) (by
    constructor
    · exact fun h r hr hi => h r ((t.spec r).mpr ⟨hr.2,hi⟩) hr.1
    · intro h r hr hw
      obtain ⟨hv,hi⟩ := (t.spec r).mp hr
      exact h r ⟨hw,hv⟩ hi)

omit [DecidableEq V] in
def start (t : Table G v) : G → Bool :=
  let _ : DecidablePred (IsKS (St G v)) := testKS t
  pick t.keys (IsKS (St G v))

omit [DecidableEq V] in
theorem start_ok (h : ∃ f, IsKS (St G v) f) : IsKS (St G v) (start t) := by
  let _ : DecidablePred (IsKS (St G v)) := testKS t
  exact pick_ok t.keys (IsKS (St G v)) (valid_on t) h

def Fits (w v : V) (f g : G → Bool) :=
  IsKS (St G v) g ∧ AgreeOn (edgeGroup G w v) g f

abbrev testFits (t : Table G v) (w : V) (f : G → Bool) : DecidablePred (Fits w v f) :=
  fun g =>
    let _ := testKS t g
    let _ := testEdge t w g f
    show Decidable (IsKS (St G v) g ∧ AgreeOn (edgeGroup G w v) g f) from inferInstance

def nextColor (t : Table G v) (w : V) (f : G → Bool) : G → Bool :=
  let _ : DecidablePred (Fits w v f) := testFits t w f
  pick t.keys (Fits w v f)

theorem next_ok (w : V) (f : G → Bool) (h : ∃ g, Fits w v f g) :
    Fits w v f (nextColor t w f) := by
  let _ : DecidablePred (Fits w v f) := testFits t w f
  apply pick_ok t.keys (Fits w v f) _ h
  intro a b he ha
  refine ⟨valid_on t a b he ha.1,fun r hr hi => ?_⟩
  exact (he r ((t.spec r).mpr ⟨hr.2,hi⟩)).trans (ha.2 r hr hi)
end KSProbe.Search
#print axioms KSProbe.Search.start_ok
#print axioms KSProbe.Search.next_ok

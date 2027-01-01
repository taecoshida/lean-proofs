module

public import Carriers

@[expose] public section

/-!
Homotopies carried by acyclic subcomplexes. All homology groups here use
the project convention of an augmented differential and integral coefficients.
-/
namespace VChain.Frame
noncomputable section
variable {A B C : Frame} {K : Set A.I} {L : Set B.I} {M : Set C.I}
  {u v : A.E →ₗ[ℤ] B.E} {w : B.E →ₗ[ℤ] C.E} {P : A.I → Set B.I} {k : ℕ}

theorem Carrier.homotopy (hp : A.Carrier K B L P) (hu : A.MapOn K B L u)
    (hv : A.MapOn K B L v) (cu : A.Carried K B P u) (cv : A.Carried K B P v) :
    ∃ H : A.E →ₗ[ℤ] B.E, ∀ i ∈ K, H (A.b i) ∈ B.ch (P i) (A.r i + 1) ∧
      B.d (H (A.b i)) = u (A.b i) - v (A.b i) - H (A.d (A.b i)) := by
  classical
  let step (i : A.I) (z : B.E) := if h : ∃ t ∈ B.ch (P i) (A.r i+1),
      B.d t = u (A.b i) - v (A.b i) - z then h.choose else 0
  obtain ⟨H,hH⟩ := recursion A B step
  refine ⟨H,?_⟩
  intro i hi
  induction i using (measure A.r).wf.induction with
  | h i ih =>
    have hw : ∃ t ∈ B.ch (P i) (A.r i+1),
        B.d t = u (A.b i) - v (A.b i) - H (A.d (A.b i)) := by
      by_cases hz : A.r i = 0
      · refine ⟨0,Submodule.zero_mem _,?_⟩
        rw [A.uniq i hz,hu.aug,hv.aug,dbase,map_zero,map_zero,sub_self,sub_zero]
      have hm : H (A.d (A.b i)) ∈ B.ch (P i) (A.r i) := by
        apply toSp H (face i)
        rintro j ⟨hj,e⟩
        rw [← e]
        exact inc (hp.mono hi hj) (ih j (show A.r j < A.r i by omega) (hp.down hi hj)).1
      apply hp.fill i hi hz (Submodule.sub_mem _ (Submodule.sub_mem _ (cu i hi) (cv i hi)) hm)
      have he := onSp (u := B.d.comp H) (v := u - v - H.comp A.d) (face i)
        (by
          rintro j ⟨hj,e⟩
          exact (ih j (show A.r j < A.r i by omega) (hp.down hi hj)).2)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply,A.dd,map_zero,sub_zero] at he
      rw [map_sub,map_sub,hu.comm i hi,hv.comm i hi,he,sub_self]
    rw [hH, show step i (H (A.d (A.b i))) = hw.choose by simp [step,hw]]
    exact hw.choose_spec

theorem Carrier.diff (hp : A.Carrier K B L P) (hu : A.MapOn K B L u)
    (hv : A.MapOn K B L v) (cu : A.Carried K B P u) (cv : A.Carried K B P v)
    {z : A.E} (hz : z ∈ A.ch K k) (hc : A.d z = 0) :
    ∃ t ∈ B.ch L (k+1), B.d t = u z - v z := by
  obtain ⟨H,hH⟩ := hp.homotopy hu hv cu cv
  refine ⟨H z,?_,?_⟩
  · apply toSp H hz
    rintro i ⟨hi,rfl⟩
    exact inc (hp.target i hi) (hH i hi).1
  · have he := onSp (u := B.d.comp H) (v := u - v - H.comp A.d) hz
      (fun i hi => (hH i hi.1).2)
    simpa only [LinearMap.comp_apply,LinearMap.sub_apply,hc,map_zero,sub_zero] using he

def Z (A : Frame) (K : Set A.I) (k : ℕ) := A.ch K k ⊓ LinearMap.ker A.d
def D (A : Frame) (K : Set A.I) (k : ℕ) :=
  ((A.ch K (k+1)).map A.d).comap (A.Z K k).subtype
abbrev Hom (A : Frame) (K : Set A.I) (k : ℕ) := A.Z K k ⧸ A.D K k

def MapOn.cy (hu : A.MapOn K B L u) (k : ℕ) : A.Z K k →ₗ[ℤ] B.Z L k :=
  (u.comp (A.Z K k).subtype).codRestrict _ fun z => by
    refine ⟨hu.maps z.property.1, LinearMap.mem_ker.mpr ?_⟩
    change B.d (u z.val) = 0
    rw [hu.dmap z.property.1,LinearMap.mem_ker.mp z.property.2,map_zero]

def MapOn.hom (hu : A.MapOn K B L u) (k : ℕ) :
    A.Hom K k →ₗ[ℤ] B.Hom L k :=
  (A.D K k).mapQ (B.D L k) (hu.cy k) (by
    intro z hz
    obtain ⟨t,ht,he⟩ := (show ∃ t ∈ A.ch K (k+1), A.d t = z.val from hz)
    exact ⟨u t,hu.maps ht,(hu.dmap ht).trans (congrArg u he)⟩)

theorem comp_hom (hw : B.MapOn L C M w) (hu : A.MapOn K B L u) (z : A.Hom K k) :
    (hw.comp hu).hom k z = hw.hom k (hu.hom k z) := by
  induction z using Submodule.Quotient.induction_on with
  | _ z => rfl

theorem id_hom (z : A.Hom K k) : (identity A K).hom k z = z := by
  induction z using Submodule.Quotient.induction_on with
  | _ z => rfl

theorem Carrier.equal (hp : A.Carrier K B L P) (hu : A.MapOn K B L u)
    (hv : A.MapOn K B L v) (cu : A.Carried K B P u) (cv : A.Carried K B P v)
    (z : A.Hom K k) : hu.hom k z = hv.hom k z := by
  induction z using Submodule.Quotient.induction_on with
  | _ z =>
    change (Submodule.Quotient.mk (hu.cy k z) : B.Hom L k) =
      Submodule.Quotient.mk (hv.cy k z)
    apply (Submodule.Quotient.eq _).mpr
    exact hp.diff hu hv cu cv z.property.1 (LinearMap.mem_ker.mp z.property.2)

end
end VChain.Frame
#print axioms VChain.Frame.Carrier.homotopy
#print axioms VChain.Frame.Carrier.equal

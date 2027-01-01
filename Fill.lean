module

public import Quotients

@[expose] public section

/-! Contractible subsets are acyclic for augmented singular chains. -/
namespace VChain.Sing
noncomputable section
open VChain.Frame Convexity
variable {X : Type} [TopologicalSpace X] {k : ℕ}

theorem point_bd (p : C(Dm 1,X)) : bd X (atom p) = atom (voidMap X) := by
  rw [bd_atom,Fin.sum_univ_one,void_eq (p.comp _)]
  simp [sign]

def atPt (a : X) : C(Dm 1,X) := ContinuousMap.const _ a

def segmentTo [PathConnectedSpace X] (a : X) (f : C(Dm 1,X)) : C(Dm 2,X) :=
  let γ := PathConnectedSpace.somePath a (f (StdSimplex.single 0))
  ⟨fun x => γ (StdSimplex.homeomorphI x),
    γ.continuous.comp StdSimplex.homeomorphI.continuous⟩

theorem segment_bd [PathConnectedSpace X] (a : X) (f : C(Dm 1,X)) :
    bd X (atom (segmentTo a f)) = atom f - atom (atPt a) := by
  have h0 : (segmentTo a f).comp (faceMap 0) = f := by
    ext x : 1
    rw [Subsingleton.elim x (StdSimplex.single 0)]
    have e : faceMap (0 : Fin 2) (StdSimplex.single 0) = StdSimplex.single 1 :=
      StdSimplex.map_single _ _
    simp [segmentTo,e]
  have h1 : (segmentTo a f).comp (faceMap 1) = atPt a := by
    ext x : 1
    rw [Subsingleton.elim x (StdSimplex.single 0)]
    have e : faceMap (1 : Fin 2) (StdSimplex.single 0) = StdSimplex.single 0 :=
      StdSimplex.map_single _ _
    simp [segmentTo,e,atPt]
  rw [bd_atom,Fin.sum_univ_two,h0,h1]
  simp [sign,sub_eq_add_neg]

def low [PathConnectedSpace X] (a : X) : Group X →ₗ[ℤ] Group X :=
  extendCell fun p => match p with
  | ⟨0,_⟩ => atom (atPt a)
  | ⟨1,f⟩ => atom (segmentTo a f)
  | _ => 0

theorem all_fills (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    (sing X).Fills Set.univ := by
  intro k z hz hc
  match k with
  | k+2 => exact positive_fill hz hc
  | 0 =>
    let a := Classical.arbitrary X
    refine ⟨low a z,?_,?_⟩
    · apply toSp (low a) hz
      rintro ⟨m,p⟩ ⟨_,e⟩
      change m = 0 at e
      subst m
      rw [sing_b,low,extend_one]
      exact atom_mem (Set.mem_univ _)
    · apply onSp (u := (bd X).comp (low a)) (v := LinearMap.id) hz
      rintro ⟨m,p⟩ ⟨_,e⟩
      change m = 0 at e
      subst m
      rw [sing_b,LinearMap.comp_apply,LinearMap.id_apply,low,extend_one,void_eq p]
      exact point_bd _
  | 1 =>
    let a := Classical.arbitrary X
    refine ⟨low a z,?_,?_⟩
    · apply toSp (low a) hz
      rintro ⟨m,p⟩ ⟨_,e⟩
      change m = 1 at e
      subst m
      rw [sing_b,low,extend_one]
      exact atom_mem (Set.mem_univ _)
    · have h := onSp (u := (bd X).comp (low a))
        (v := LinearMap.id - (low a).comp (bd X)) hz (by
          rintro ⟨m,p⟩ ⟨_,e⟩
          change m = 1 at e
          subst m
          rw [sing_b,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
            LinearMap.comp_apply]
          change bd X (low a (atom p)) = atom p - low a (bd X (atom p))
          rw [point_bd]
          simp only [low,atom,extend_one]
          exact segment_bd a p)
      change bd X z = 0 at hc
      simpa only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,hc,
        map_zero,sub_zero] using h

def incl (S : Set X) : C(S,X) := ⟨Subtype.val,continuous_subtypeVal⟩

def inSet (p : C(Dm k,X)) (S : Set X) (h : ∀ x, p x ∈ S) : C(Dm k,S) :=
  ⟨fun x => ⟨p x,h x⟩,p.continuous.subtype_mk _⟩

def cut (S : Set X) : Group X →ₗ[ℤ] Group S := by
  classical
  exact extendCell fun p => if h : imageOf p ⊆ S then
    atom (inSet p.2 S (fun x => h ⟨x,rfl⟩)) else 0

theorem cut_atom {S : Set X} (p : C(Dm k,X)) (h : Set.range p ⊆ S) :
    cut S (atom p) = atom (inSet p S (fun x => h ⟨x,rfl⟩)) := by
  classical
  rw [cut,atom,extend_one,dite_eq_left (show imageOf ⟨k,p⟩ ⊆ S from h)]

theorem move_inj (S : Set X) : Function.Injective (move (incl S)) := by
  have h : (cut S).comp (move (incl S)) = LinearMap.id := by
    apply cell_ext
    intro m p
    rw [LinearMap.comp_apply,LinearMap.id_apply,move_atom,cut_atom _ (by
      rintro _ ⟨x,rfl⟩
      exact (p x).property)]
    rfl
  exact Function.LeftInverse.injective (g := cut S) (fun z => DFunLike.congr_fun h z)

theorem cut_ch {S : Set X} {z : Group X} (hz : z ∈ (sing X).ch (inside S) k) :
    cut S z ∈ allCh S k ∧ move (incl S) (cut S z) = z := by
  constructor
  · apply toSp (cut S) hz
    rintro ⟨m,p⟩ ⟨hp,rfl⟩
    rw [sing_b]
    change cut S (atom p) ∈ _
    rw [cut_atom p hp]
    exact atom_mem (Set.mem_univ _)
  · apply onSp (u := (move (incl S)).comp (cut S)) (v := LinearMap.id) hz
    rintro ⟨m,p⟩ ⟨hp,rfl⟩
    rw [sing_b,LinearMap.comp_apply,LinearMap.id_apply]
    change move (incl S) (cut S (atom p)) = atom p
    rw [cut_atom p hp,move_atom]
    rfl

theorem inside_fills (S : Set X) [ContractibleSpace S] : (sing X).Fills (inside S) := by
  intro k z hz hc
  obtain ⟨hm,he⟩ := cut_ch hz
  have h : bd S (cut S z) = 0 := by
    apply move_inj S
    rw [← move_bd,he,map_zero]
    exact hc
  obtain ⟨w,hw,ew⟩ := all_fills S hm h
  refine ⟨move (incl S) w,move_ch _ ?_ hw,?_⟩
  · rintro ⟨m,p⟩ _ _ ⟨x,rfl⟩
    exact (p x).property
  · change bd X (move (incl S) w) = z
    change bd S w = _ at ew
    rw [move_bd,ew,he]

end
end VChain.Sing
#print axioms VChain.Sing.inside_fills

module
public import InvariantFactors
@[expose] public section

/-! The width of a cyclic summand is the indicator of prime-power divisibility. -/
open Module Layers
namespace SingleSlot
noncomputable section
variable (p m a : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem generated :
    ∃ g : ℤ →ₗ[ℤ] level (ZMod m) p a, Function.Surjective g := by
  let f := (LinearMap.lsmul ℤ (ZMod m) (↑(p^a:ℕ):ℤ))
  let g : ℤ →ₗ[ℤ] ZMod m := (Int.castRingHom (ZMod m)).toAddMonoidHom.toIntLinearMap
  refine ⟨f.rangeRestrict.comp g,?_⟩
  rintro ⟨_,x,rfl⟩
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective x
  exact ⟨z,Subtype.ext (congrArg f hz)⟩

theorem width_le_one : width p (ZMod m) a ≤ 1 := by
  obtain ⟨g,hg⟩ := generated p m a
  have t : width p (ZMod m) a ≤ dim p ℤ :=
    LinearMap.finrank_le_finrank_of_surjective (mod_surj p hg)
  rw [free_dim,Module.finrank_self] at t
  exact t

theorem survives [NeZero m] (h : p^(a+1) ∣ m) : 0 < width p (ZMod m) a := by
  let X := level (ZMod m) p a
  let v : X := ⟨(↑(p^a:ℕ):ℤ) • (1:ZMod m),1,rfl⟩
  have hn : ModN.mkQ p v ≠ 0 := by
    intro he
    obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp he
    have hv : v.val ∈ level (ZMod m) p (a+1) :=
      (step_spec _ _ _ _).mpr ⟨u,congrArg Subtype.val hu⟩
    obtain ⟨y,hy⟩ := hv
    change (↑(p^(a+1):ℕ):ℤ) • y = (↑(p^a:ℕ):ℤ) • (1:ZMod m) at hy
    have hh := congrArg (ZMod.castHom h (ZMod (p^(a+1)))) hy
    simp only [zsmul_eq_mul,Int.cast_natCast,map_mul,map_natCast,ZMod.natCast_self,
      zero_mul,mul_one] at hh
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hh.symm
    exact Nat.not_succ_le_self a ((Nat.pow_dvd_pow_iff_le_right
      (Fact.out : Nat.Prime p).one_lt).mp hd)
  exact finrank_pos_iff.mpr ⟨_,_,hn⟩

theorem vanishes (h : ¬ p^(a+1) ∣ m) : width p (ZMod m) a = 0 := by
  let t := p^(a+1)
  have hdiv : t.gcd m ∣ p^a := by
    obtain ⟨k,hk,e⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
      (Nat.gcd_dvd_left (p^(a+1)) m)
    have ne : k ≠ a+1 := by
      intro he
      rw [he] at e
      exact h (e ▸ Nat.gcd_dvd_right (p^(a+1)) m)
    rw [show t.gcd m = p^k from e]
    exact pow_dvd_pow p (by omega)
  obtain ⟨u,hu⟩ := hdiv
  have ha : (↑(p^a:ℕ) : ZMod m) = (↑t : ZMod m) * ↑(t.gcdA m) * ↑u := by
    have eq := congrArg (Int.cast : ℤ → ZMod m) (Nat.gcd_eq_gcd_ab t m)
    simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul,ZMod.natCast_self,zero_mul,add_zero] at eq
    rw [hu,Nat.cast_mul,eq]
  let X := level (ZMod m) p a
  have hz (x : ModN X p) : x = 0 := by
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    obtain ⟨z,hz⟩ := y.property
    have hm : y.val ∈ level (ZMod m) p (a+1) := by
      refine ⟨(↑(t.gcdA m) : ZMod m) * ↑u * z,?_⟩
      change (↑t : ℤ) • _ = y.val
      change (↑(p^a:ℕ):ℤ) • z = y.val at hz
      rw [← hz,zsmul_eq_mul,zsmul_eq_mul,Int.cast_natCast,Int.cast_natCast,ha]
      ring
    obtain ⟨w,hw⟩ := (step_spec _ _ _ _).mp hm
    exact ⟨w,Subtype.ext hw⟩
  let : Subsingleton (ModN X p) := ⟨fun x y => (hz x).trans (hz y).symm⟩
  exact finrank_zero_of_subsingleton (R:=ZMod p) (M:=ModN X p)

theorem cyclic_width [NeZero m] : width p (ZMod m) a = if p^(a+1) ∣ m then 1 else 0 := by
  split
  · exact le_antisymm (width_le_one p m a) (survives p m a ‹_›)
  · exact vanishes p m a ‹_›
end
end SingleSlot
#print axioms SingleSlot.cyclic_width

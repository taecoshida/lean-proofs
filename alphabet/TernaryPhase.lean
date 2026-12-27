import GPhase
import Threshold

/-! Translate the ternary flat-array certificates to the q-ary extremal functions. -/
namespace GQ.Alphabet
open TernaryAssembly Rec

variable {D n H : ℕ}
theorem three_lines {R : Type} [CommRing R] {g : Grid 3 (Fin D) → R} :
    Lines g ↔ FlatLines g := by
  simp only [Lines,FlatLines,Fin.sum_univ_three]

theorem three_circuit {g : Grid 3 (Fin D) → ℚ} :
    Circuit g ↔ FlatCircuit g := by
  simp only [Circuit,FlatCircuit,three_lines,Q4.Supported]

theorem witness {f : Grid 3 (Fin D) → ℤ} (h : FlatProfile n f)
    {A : ℤ → ℤ → Prop} (ha : A (2^(n+1)) (3*2^(n+1))) :
    Attains 3 A D (3*2^(n+1)) := by
  obtain ⟨hl,hc,_,hp,h1,h2,hb⟩ := h
  refine ⟨2^(n+1),f,by positivity,?_,?_⟩
  · push_cast; exact ha
  · push_cast
    exact ⟨three_lines.mpr hl,three_circuit.mpr hc,hp,h1,h2,hb⟩

theorem ternary_strict (κ : ℝ) (hk : 1 ≤ κ) (hu : κ < 3) (D : ℕ) :
    maxHeight 3 (within κ) D ≤ 2 := by
  obtain ⟨f,hf⟩ := pad_dimension (by decide : 2 ≤ 3) (unit_profile 3) (Nat.zero_le D)
  have h : Attains 3 (within κ) D 1 :=
    ⟨1,f,by decide,by simpa [within] using hk,by simpa using hf⟩
  obtain ⟨m,g,hm,hb,_,hc,hp,_,hy,hz⟩ := h.attained (by decide)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold within at hb
  have hlt : (maxHeight 3 (within κ) D : ℤ) < 3*m := by
    exact_mod_cast (hb.trans_lt (mul_lt_mul_of_pos_right hu hm'))
  exact_mod_cast (three_circuit.mp hc).height_le_two_of_bounds hp hy hz hlt

def beginD := 2*(24*3^10)+32*3^10
def scale := 24*3^10
def exponent (D : ℕ) := (D-32*3^10)/(24*3^10)-2
theorem linear_exponent (D : ℕ) (hd : 2*(beginD+scale) ≤ D) :
    D ≤ (2*scale)*exponent D := by
  unfold beginD scale at hd
  unfold exponent scale
  omega
end GQ.Alphabet
#print axioms GQ.Alphabet.ternary_strict

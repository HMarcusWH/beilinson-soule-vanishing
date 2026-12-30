module

public import Research.HeckeHeight
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
Extending a character from a point stabilizer. The compatibility
condition compares the restrictions to the two-point stabilizers.
No index bound on these subgroups is needed.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.EdgeCharacter

open DescentGraph

variable {V G : Type} [Group G] [MulAction G V] (D : Data V)

structure Mirrors (H : Type) [Group H] [MulAction H V] : Prop where
  act : ∀ (g : H) {x y}, D.E x y → D.E (g • x) (g • y)
  pair : ∀ {x y}, D.E x y → ∃ g : H, g • x = y ∧ g • y = x
  tri : ∀ {x y z}, D.E x y → D.n x = D.n y → D.E x z → D.n z < D.n x →
    D.E y z → ∃ g : H, g • x = y ∧ g • y = x ∧ g • z = z
  sq : ∀ {x y z w}, D.E x y → D.n y < D.n x → D.E x z → D.n z < D.n x →
    y ≠ z → D.E y w → D.n w < D.n y → D.E z w → D.n w < D.n z →
    ∃ g : H, g • x = y ∧ g • y = x ∧ g • w = z ∧ g • z = w

structure Crossed (F : G → V → ℚ) : Prop where
  rule : ∀ g h : G, ∀ x : V, F (g*h) x = F g (h • x) + F h x
  agree : ∀ {x y}, D.E x y → ∀ g : G, g • x = x → g • y = y → F g x = F g y

variable (R : Mirrors D G) (F : G → V → ℚ) (C : Crossed D F)

def edge (R : Mirrors D G) (F : G → V → ℚ) (x y : V) : ℚ := by
  classical
  exact if h : D.E x y then
    (F (R.pair h).choose x - F (R.pair h).choose y)/2 else 0

include C in
theorem inverse (g : G) (x : V) : F g⁻¹ (g • x) = -F g x := by
  have b := C.rule 1 1 x
  simp only [one_mul,one_smul] at b
  have a := C.rule g⁻¹ g x
  rw [inv_mul_cancel] at a
  linarith

include C in
theorem same {x y : V} (e : D.E x y) (a b : G)
    (u : a • x = b • x) (v : a • y = b • y) :
    F a x - F a y = F b x - F b y := by
  have l := C.agree e (b⁻¹ * a)
    (by rw [mul_smul,u,inv_smul_smul]) (by rw [mul_smul,v,inv_smul_smul])
  rw [C.rule,C.rule,u,v,inverse D F C,inverse D F C] at l
  linarith

include R C in
theorem by_swap {x y : V} (e : D.E x y) (g : G)
    (hx : g • x = y) (hy : g • y = x) :
    edge D R F x y = (F g x - F g y)/2 := by
  have a := (R.pair e).choose_spec
  unfold edge
  rw [dite_eq_left e,same D F C e _ g (a.1.trans hx.symm) (a.2.trans hy.symm)]

include R C in
theorem reverse {x y : V} (e : D.E x y) :
    edge D R F x y + edge D R F y x = 0 := by
  obtain ⟨g,hx,hy⟩ := R.pair e
  rw [by_swap D R F C e g hx hy, by_swap D R F C (D.sym e) g hy hx]
  linarith

include R C in
theorem equivariant {x y : V} (e : D.E x y) (g : G) :
    edge D R F (g • x) (g • y) =
      edge D R F x y + F g y - F g x := by
  obtain ⟨h,hx,hy⟩ := R.pair e
  have x' : (g*h*g⁻¹) • (g • x) = g • y := by
    rw [mul_smul,inv_smul_smul,mul_smul,hx]
  have y' : (g*h*g⁻¹) • (g • y) = g • x := by
    rw [mul_smul,inv_smul_smul,mul_smul,hy]
  rw [by_swap D R F C (R.act g e) _ x' y',by_swap D R F C e _ hx hy]
  simp only [C.rule,inv_smul_smul,inverse D F C,hx,hy]
  linarith

include R C in
theorem closed : Closed D (edge D R F) := by
  refine ⟨reverse D R F C,?_,?_⟩
  · intro x y z xy h xz lt yz
    obtain ⟨g,gx,gy,gz⟩ := R.tri xy h xz lt yz
    have a := equivariant D R F C xy g
    have b := equivariant D R F C yz g
    have c := equivariant D R F C (D.sym xz) g
    rw [gx,gy] at a
    rw [gy,gz] at b
    rw [gz,gx] at c
    linarith [reverse D R F C xy,reverse D R F C xz,reverse D R F C yz]
  · intro x y z w xy ly xz lz ne yw lwy zw lwz
    obtain ⟨g,gx,gy,gw,gz⟩ := R.sq xy ly xz lz ne yw lwy zw lwz
    have a := equivariant D R F C xy g
    have b := equivariant D R F C yw g
    have c := equivariant D R F C (D.sym zw) g
    have d := equivariant D R F C (D.sym xz) g
    rw [gx,gy] at a
    rw [gy,gw] at b
    rw [gw,gz] at c
    rw [gz,gx] at d
    linarith [reverse D R F C xy,reverse D R F C xz,reverse D R F C yw,
      reverse D R F C zw]

include R C in
theorem extend :
    ∃ φ : G → ℚ, (∀ g h, φ (g*h) = φ g + φ h) ∧
      ∀ g x, g • x = x → φ g = F g x := by
  let B := edge D R F
  have zero : B D.o D.o = 0 := by
    by_cases h : D.E D.o D.o
    · change edge D R F D.o D.o = 0
      linarith [reverse D R F C h]
    · simp [B,edge,h]
  let P := pot D B
  let L : G → V → ℚ := fun g x => F g x - P (g • x) + P x
  have eq (g : G) (x : V) : L g x = L g D.o := by
    apply DescentGraph.constant D (L g)
    intro a b h
    have d : P b - P a = edge D R F a b :=
      integrate D B zero (closed D R F C) h
    have e : P (g • b) - P (g • a) = edge D R F (g • a) (g • b) :=
      integrate D B zero (closed D R F C) (R.act g h)
    dsimp only [L]
    linarith [equivariant D R F C h g]
  refine ⟨fun g => L g D.o,?_,?_⟩
  · intro g h
    change L (g*h) D.o = L g D.o + L h D.o
    rw [← eq g (h • D.o)]
    dsimp only [L]
    rw [C.rule,mul_smul]
    linarith
  · intro g x gx
    change L g D.o = F g x
    rw [← eq g x]
    dsimp only [L]
    rw [gx]
    linarith

end BeilinsonSoule.EdgeCharacter

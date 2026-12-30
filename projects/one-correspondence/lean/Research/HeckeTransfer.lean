module

public import Research.HeckeCharacter
public import Mathlib.Tactic.Group

/-!
Comparison on adjacent stabilizers and propagation to an entire finite
set of places. A representative k for an oriented edge maps its first
endpoint to the base vertex and the other to u⁻¹ times that vertex.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.EdgeTransfer

open DescentGraph EdgeCharacter

variable {V G : Type} [Group G] [MulAction G V] (D : Data V)

structure Frames (H : Type) [Group H] [MulAction H V] where
  r : V → H
  send : ∀ x, r x • x = D.o

variable (R : Frames D G) (f : G → ℚ)

def value (g : G) (x : V) : ℚ := f (R.r (g • x) * g * (R.r x)⁻¹)

structure Character : Prop where
  add : ∀ g h : G, g • D.o = D.o → h • D.o = D.o → f (g*h) = f g + f h

variable (h : Character D f)

theorem inv_send (x : V) : (R.r x)⁻¹ • D.o = x := by
  rw [← R.send x,inv_smul_smul]

theorem fixes (g : G) (x : V) :
    (R.r (g • x) * g * (R.r x)⁻¹) • D.o = D.o := by
  rw [mul_smul,inv_send D R,mul_smul,R.send]

include h in
theorem cocycle (g l : G) (x : V) :
    value D R f (g*l) x = value D R f g (l • x) + value D R f l x := by
  unfold value
  rw [← h.add _ _ (fixes D R g (l • x)) (fixes D R l x),mul_smul]
  congr 1
  group

include h in
theorem conjugate (a b : G) (ha : a • D.o = D.o) (hb : b • D.o = D.o) :
    f (a*b*a⁻¹) = f b := by
  have e := h.add 1 1 (one_smul _ _) (one_smul _ _)
  rw [one_mul] at e
  have inv : a⁻¹ • D.o = D.o := by rw [← ha,inv_smul_smul,ha]
  have r := h.add a a⁻¹ ha inv
  rw [mul_inv_cancel] at r
  rw [h.add _ _ (by rw [mul_smul,hb,ha]) inv,h.add _ _ ha hb]
  linarith

include h in
theorem change (g : G) (x : V) (gx : g • x = x) (t : G) (tx : t • x = D.o) :
    value D R f g x = f (t*g*t⁻¹) := by
  have ti : t⁻¹ • D.o = x := by rw [← tx, inv_smul_smul]
  have a : (R.r x*t⁻¹) • D.o = D.o := by rw [mul_smul,ti,R.send]
  have b : (t*g*t⁻¹) • D.o = D.o := by rw [mul_smul,ti,mul_smul,gx,tx]
  rw [← conjugate D f h _ _ a b]
  unfold value
  rw [gx]
  congr 1
  group

include h in
theorem compare (x y : V) (g t u : G) (gx : g • x = x) (gy : g • y = y)
    (tx : t • x = D.o) (ty : (u*t) • y = D.o)
    (ok : ∀ b : G, b • D.o = D.o → (u*b*u⁻¹) • D.o = D.o → f b = f (u*b*u⁻¹)) :
    value D R f g x = value D R f g y := by
  rw [change D R f h _ _ gx t tx,change D R f h _ _ gy (u*t) ty]
  have ti : t⁻¹ • D.o = x := by rw [← tx,inv_smul_smul]
  have ui : (u*t)⁻¹ • D.o = y := by rw [← ty,inv_smul_smul]
  have e : (u*t)*g*(u*t)⁻¹ = u*(t*g*t⁻¹)*u⁻¹ := by group
  have b : ((u*t)*g*(u*t)⁻¹) • D.o = D.o := by rw [mul_smul,ui,mul_smul,gy,ty]
  rw [e] at b ⊢
  exact ok _ (by rw [mul_smul,ti,mul_smul,gx,tx]) b

include h in
theorem descent (M : Mirrors D G)
    (ok : ∀ x y, D.E x y → ∀ g : G, g • x = x → g • y = y →
      value D R f g x = value D R f g y) :
    ∃ φ : G → ℚ, (∀ g h, φ (g*h) = φ g + φ h) ∧ ∀ g, g • D.o = D.o → φ g = f g := by
  have c : Crossed D (value D R f) := ⟨cocycle D R f h, fun {x y} => ok x y⟩
  obtain ⟨φ,hφ,fit⟩ := extend D M _ c
  refine ⟨φ,hφ,?_⟩
  intro g g0
  rw [fit g _ g0,change D R f h _ _ g0 1 (one_smul G _),one_mul,inv_one,mul_one]

include h in
theorem simultaneous {x a b y : V} (g : G)
    (u : G) (s t r : G) (gx : g • x = x) (ga : g • a = a)
    (gb : g • b = b) (gy : g • y = y)
    (sx : s • x = D.o) (sa : (u*s) • a = D.o)
    (ta : t • a = D.o) (tb : (u*t) • b = D.o)
    (rb : r • b = D.o) (ry : (u*r) • y = D.o)
    (ok : ∀ z : G, z • D.o = D.o → (u*z*u⁻¹) • D.o = D.o → f z = f (u*z*u⁻¹)) :
    value D R f g x = value D R f g y :=
  (compare D R f h x a g s u gx ga sx sa ok).trans
    ((compare D R f h a b g t u ga gb ta tb ok).trans
      (compare D R f h b y g r u gb gy rb ry ok))

end BeilinsonSoule.EdgeTransfer

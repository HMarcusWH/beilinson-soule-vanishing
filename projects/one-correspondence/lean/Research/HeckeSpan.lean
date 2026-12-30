module

public import Research.HeckeTransfer
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
The linear form of the graph argument. The map π needs the
homomorphism law only on the base stabilizer. In applications it
is the map to ordinary first homology of the orbit graph.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.EdgeSpan

open DescentGraph EdgeCharacter EdgeTransfer

variable {V G M : Type} [Group G] [MulAction G V] [AddCommGroup M] [Module ℚ M]
  (D : Data V) (π : G → M)

def images (S : Set G) : Set M :=
  {z | ∃ u ∈ S, ∃ b : G, b • D.o = D.o ∧ (u*b*u⁻¹) • D.o = D.o ∧
    z = π b - π (u*b*u⁻¹)}

structure DataAtOrigin (U : Set G) : Prop where
  map : ∀ x y, x • D.o = D.o → y • D.o = D.o → π (x*y) = π x + π y
  vanish : ∀ x ∈ U, x • D.o = D.o ∧ π x = 0
  global : ∀ χ : G → ℚ, (∀ g h, χ (g*h) = χ g + χ h) →
    (∀ x ∈ U, χ x = 0) → ∀ g, g • D.o = D.o → χ g = 0

variable (R : Frames D G) {U : Set G} (A : DataAtOrigin D π U)
  (S : Set G)

include A in
theorem linear (l : M →ₗ[ℚ] ℚ) : Character D (fun g => l (π g)) where
  add := by
    intro g h a b
    rw [A.map g h a b,map_add]

include R A in
theorem generate (P : Mirrors D G)
    (adj : ∀ x y, D.E x y → ∃ t : G, ∃ u ∈ S, t • x = D.o ∧ (u*t) • y = D.o)
    (b : G) (hb : b • D.o = D.o) : π b ∈ Submodule.span ℚ (images D π S) := by
  by_contra e
  let B := Submodule.span ℚ (images D π S)
  have nz : B.mkQ (π b) ≠ 0 := by
    exact fun eq => e ((Submodule.Quotient.mk_eq_zero B).mp eq)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℚ nz
  let q := l.comp B.mkQ
  let f : G → ℚ := fun g => q (π g)
  have a : Character D f := linear D π A q
  have cmp : ∀ x y, D.E x y → ∀ g : G, g • x = x → g • y = y →
      value D R f g x = value D R f g y := by
    intro x y he g hx hy
    obtain ⟨t,u,hu,tx,ty⟩ := adj x y he
    apply EdgeTransfer.compare D R f a x y g t u hx hy tx ty
    intro z h1 h2
    have mem : π z - π (u*z*u⁻¹) ∈ B :=
      Submodule.subset_span ⟨u,hu,z,h1,h2,rfl⟩
    have eq : B.mkQ (π z - π (u*z*u⁻¹)) = 0 :=
      (Submodule.Quotient.mk_eq_zero B).mpr mem
    rw [map_sub,sub_eq_zero] at eq
    exact congrArg l eq
  obtain ⟨χ,add,fit⟩ := descent D R f a P cmp
  have zero : ∀ x ∈ U, χ x = 0 := by
    intro x hx
    obtain ⟨m,n⟩ := A.vanish x hx
    rw [fit x m]
    dsimp only [f]
    rw [n,map_zero]
  exact hl ((fit b hb).symm.trans (A.global χ add zero b hb))

omit [Module ℚ M] in
theorem exchange (u t : G) {x y : V} (tx : t • x = D.o) (ty : (u*t) • y = D.o)
    (g : G) (gx : g • x = x) (gy : g • y = y) :
    π (t*g*t⁻¹) - π ((u*t)*g*(u*t)⁻¹) ∈ images D π {u} := by
  have e : (u*t)*g*(u*t)⁻¹ = u*(t*g*t⁻¹)*u⁻¹ := by group
  have ti : t⁻¹ • D.o = x := by rw [← tx, inv_smul_smul]
  have ui : (u*t)⁻¹ • D.o = y := by rw [← ty, inv_smul_smul]
  refine ⟨u,rfl,t*g*t⁻¹,?_,?_,?_⟩
  · rw [mul_smul,ti,mul_smul,gx,tx]
  · rw [← e,mul_smul,ui,mul_smul,gy,ty]
  · rw [e]

include A in
theorem frame_value (t s g : G) {x : V} (tx : t • x = D.o) (sx : s • x = D.o)
    (gx : g • x = x) : π (t*g*t⁻¹) = π (s*g*s⁻¹) := by
  by_contra z
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℚ (sub_ne_zero.mpr z)
  have ei : s⁻¹ • D.o = x := by rw [← sx,inv_smul_smul]
  have e : (t*s⁻¹) • D.o = D.o := by rw [mul_smul,ei,tx]
  have d : (s*g*s⁻¹) • D.o = D.o := by rw [mul_smul,ei,mul_smul,gx,sx]
  have r := EdgeTransfer.conjugate D _ (linear D π A l) _ _ e d
  have m : t*s⁻¹*(s*g*s⁻¹)*(t*s⁻¹)⁻¹ = t*g*t⁻¹ := by group
  rw [m] at r
  exact hl (by rw [map_sub,sub_eq_zero]; exact r)

include A in
theorem three (v u g k : G) (x y z : V) (s t r : G)
    (base : v • z = D.o) (hk : k • D.o = D.o)
    (kx : k • x = x) (ky : k • y = y) (kz : k • z = z)
    (same : π g - π (v*g*v⁻¹) = π k - π (v*k*v⁻¹))
    (sx : s • D.o = D.o) (sy : (u*s) • x = D.o)
    (tx : t • x = D.o) (ty : (u*t) • y = D.o)
    (rx : r • y = D.o) (ry : (u*r) • z = D.o) :
    π g - π (v*g*v⁻¹) ∈ Submodule.span ℚ (images D π {u}) := by
  have e := exchange D π u s sx sy k hk kx
  have b := exchange D π u t tx ty k kx ky
  have c := exchange D π u r rx ry k ky kz
  rw [frame_value D π A s 1 k sx (one_smul G _) hk,one_mul,inv_one,mul_one,
    frame_value D π A (u*s) t k sy tx kx] at e
  rw [frame_value D π A (u*t) r k ty rx ky] at b
  rw [frame_value D π A (u*r) v k ry base kz] at c
  rw [same]
  let P := Submodule.span ℚ (images D π {u})
  have sum := P.add_mem (P.add_mem (Submodule.subset_span e) (Submodule.subset_span b))
    (Submodule.subset_span c)
  rw [sub_add_sub_cancel,sub_add_sub_cancel] at sum
  exact sum

end BeilinsonSoule.EdgeSpan

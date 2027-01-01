import RayOrbit
import FrameExtend
import PolarSpectrum

/-!
Bilinear forms for a quotient of groups. Both bar differentials act on raw chains.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pass

variable {G P H J : Type} [Group G] [Group P] [Group H] [Group J]
    {π : G →* P} {d p q : ℕ}


abbrev Box (G P : Type) := Chain P →ₗ[ℚ] Chain G →ₗ[ℚ] ℚ

def EquivBox (π : G →* P) (h : Box G P) :=
  ∀ a y x, h (shift (π a) y) (shift a x) = h y x

def VClosed (p q : ℕ) (h : Box G P) :=
  ∀ y ∈ Degree P p, Closed q (h y)

def HClosed (p q : ℕ) (h : Box G P) :=
  ∀ y ∈ Degree P (p+1), ∀ x ∈ Degree G q, h (raw y) x = 0

def Solved (π : G →* P) (p q : ℕ) (h : Box G P) :=
  ∃ (c : Box G P) (b : Box P P), EquivBox π c ∧ EquivBox (MonoidHom.id P) b ∧
    ∀ y ∈ Degree P p, ∀ x ∈ Degree G q, h y x = c (raw y) (raw x) + b y (push π x)

def Integrable (π : G →* P) (p q : ℕ) (h : Box G P) :=
  ∃ u : Box G P, EquivBox π u ∧
    ∀ y ∈ Degree P p, ∀ x ∈ Degree G q, u y (raw x) = h y x

variable {h g : Box G P}

theorem fix (hh : EquivBox π h) (y : Chain P) : Fixed π.ker (h y) := by
  intro a ha x
  have he := hh a y x
  rw [show π a = 1 from ha,shift_one] at he
  exact he

theorem hco (hh : EquivBox π h) : EquivBox π (h.comp raw) := by
  intro a y x
  rw [LinearMap.comp_apply,shift,raw_send]
  exact hh a (raw y) x

theorem vco (hh : EquivBox π h) : EquivBox π ((h.flip.comp raw).flip) := by
  intro a y x
  change h _ (raw (shift a x)) = h y (raw x)
  rw [show raw (shift a x) = shift a (raw x) from raw_send _ _]
  exact hh a y (raw x)

theorem sub (hh : EquivBox π h) (hg : EquivBox π g) : EquivBox π (h-g) := by
  intro a y x
  simp only [LinearMap.sub_apply,hh a y x,hg a y x]

omit [Group G] [Group P] in
theorem lift_closed (hf : HClosed p (q+1) h)
    (hi : ∀ y ∈ Degree P p, ∀ x ∈ Degree G (q+1), g y (raw x) = h y x) :
    VClosed (p+1) q (g.comp raw) := by
  intro y hy x hx
  rw [LinearMap.comp_apply,hi _ (raw_degree hy) x hx,hf y hy x hx]

omit [Group H] in
theorem one_mem_degree {s : Slat H} (hs : s.len = d) : one s ∈ Degree H d :=
  Finsupp.single_mem_supported _ _ hs

omit [Group G] in
theorem eq_on_degree {U : Type} [AddCommGroup U] [Module ℚ U]
    (f g : Chain G →ₗ[ℚ] U) (he : ∀ s : Slat G, s.len = d → f (one s) = g (one s))
    {x : Chain G} (hx : x ∈ Degree G d) : f x = g x := by
  rw [expand x,map_sum,map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [map_smul,map_smul,he s ((Finsupp.mem_supported _ _).mp hx hs)]

omit [Group G] in
theorem eps_zero {x : Chain G} (hx : x ∈ Degree G (p+1)) : ε x = 0 := by
  rw [expand x,map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  have h : s.len = p+1 := (Finsupp.mem_supported _ _).mp hx hs
  rw [map_smul,ε_one]
  cases s with
  | tip => simp [len] at h
  | add => simp [aug]

#print axioms fix
#print axioms hco
#print axioms vco
#print axioms sub
#print axioms lift_closed
#print axioms one_mem_degree
#print axioms eq_on_degree
#print axioms eps_zero

end WeightProof.Pass

import RibbonForms

/-!
Polynomials implementing the alternating vertical and horizontal corrections.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Ribbon

variable {M N G H : Type} [CommMonoid M] [CommMonoid N] [CommGroup G] [CommGroup H]
    {p q d j : ℕ}

open WeightProof.LinearBar WeightProof.Polar


variable {U V : Type} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    {T : U →ₗ[ℚ] U} {S : V →ₗ[ℚ] V} {W : Submodule ℚ U} {x : U}

def dodge (T : U →ₗ[ℚ] U) (j : ℕ) :=
  ((2:ℚ) - 2^j)⁻¹ • (T - (2:ℚ)^j • LinearMap.id)

theorem dodge_map (u : U →ₗ[ℚ] V) (hu : ∀ x, S (u x) = u (T x)) (j : ℕ) (x : U) :
    dodge S j (u x) = u (dodge T j x) := by
  simp [dodge,hu]

theorem dodge_fixed (h : T x = (2:ℚ) • x) (hj : 1 < j) : dodge T j x = x := by
  have hn : (2:ℚ)-2^j ≠ 0 := by simpa using power_ne (Nat.ne_of_lt hj)
  rw [dodge,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.id_apply,h,← sub_smul,inv_smul_smul₀ hn]

def route (T : U →ₗ[ℚ] U) : ℕ → ℕ → U →ₗ[ℚ] U
  | _,0 => LinearMap.id
  | p,d+1 => (dodge T (p+1)).comp ((route T (p+1) d).comp (isolate T 1 (d+1)))

theorem route_map (u : U →ₗ[ℚ] V) (hu : ∀ x, S (u x) = u (T x))
    (p d : ℕ) (x : U) : route S p d (u x) = u (route T p d x) := by
  induction d generalizing p x with
  | zero => rfl
  | succ d ih =>
    simp only [route,LinearMap.comp_apply,isolate_map u hu,ih,dodge_map u hu]

theorem route_fixed (h : T x = (2:ℚ) • x) (hp : 0 < p) (d : ℕ) : route T p d x = x := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    have he : T x = (2:ℚ)^1 • x := by simpa using h
    rw [route,LinearMap.comp_apply,LinearMap.comp_apply,isolate_fixed he,
      ih (by omega),dodge_fixed h (by omega)]

theorem keep_dodge (h : ∀ x ∈ W, T x ∈ W) (hx : x ∈ W) (j : ℕ) : dodge T j x ∈ W := by
  exact W.smul_mem _ (W.sub_mem (h _ hx) (W.smul_mem _ hx))

theorem keep_isolate (h : ∀ x ∈ W, T x ∈ W) (hx : x ∈ W) (d : ℕ) :
    isolate T 1 d x ∈ W := by
  induction d with
  | zero => exact hx
  | succ d ih =>
    rw [isolate]
    split
    · exact ih
    exact W.smul_mem _ (W.sub_mem (h _ ih) (W.smul_mem _ ih))

theorem keep_route (h : ∀ x ∈ W, T x ∈ W) (hx : x ∈ W) (p d : ℕ) : route T p d x ∈ W := by
  induction d generalizing p x with
  | zero => exact hx
  | succ d ih =>
    rw [route,LinearMap.comp_apply,LinearMap.comp_apply]
    exact keep_dodge h (ih (keep_isolate h hx _) _) _

#print axioms dodge_map
#print axioms dodge_fixed
#print axioms route_map
#print axioms route_fixed
#print axioms keep_dodge
#print axioms keep_isolate
#print axioms keep_route

end WeightProof.Ribbon

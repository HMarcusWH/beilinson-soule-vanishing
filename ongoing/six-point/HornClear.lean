import HornFraction

/-!
Rational equality can be realized using a common multiplicity and one common summand.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Horn

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


open WeightProof.ConfigK

open scoped nonZeroDivisors

theorem clear_letter {x y : M} (h : letter x = letter y) :
    ∃ (k : ℕ) (u : M), 0 < k ∧ u * x^k = u * y^k := by
  let G := Additive (LinearBar.Completion M)
  let zi : Module ℤ (LocalizedModule ℤ⁰ G) :=
    OreLocalization.instModuleOfIsScalarTower (R := ℤ) (R₀ := ℤ) (S := ℤ⁰) (X := G)
  let m := LocalizedModule.mkLinearMap ℤ⁰ G
  let fi : Module ℚ (LocalizedModule ℤ⁰ G) := by
    let i := IsLocalizedModule.module (A := ℚ) ℤ⁰ m
    exact i
  let g : M → G := fun a => Additive.ofMul (unitMap M a)
  have he (a b) : m (g (a*b)) = m (g a) + m (g b) := by
    rw [← map_add]
    exact congrArg m (congrArg Additive.ofMul (map_mul (unitMap M) a b))
  have hh := congrArg (realize (m ∘ g) he) h
  rw [realize_letter,realize_letter] at hh
  obtain ⟨z,hz⟩ := (IsLocalizedModule.eq_iff_exists ℤ⁰ m).mp
    (show m (g x) = m (g y) from hh)
  have hn : (z.val.natAbs : ℤ) • g x = (z.val.natAbs : ℤ) • g y := by
    change z.val • g x = z.val • g y at hz
    rcases le_total 0 z.val with h0|h0
    · rwa [Int.natAbs_of_nonneg h0]
    · rw [show (z.val.natAbs : ℤ) = -z.val by omega,neg_zsmul,neg_zsmul,hz]
  rw [natCast_zsmul,natCast_zsmul] at hn
  have ht : unitMap M (x ^ z.val.natAbs) = unitMap M (y ^ z.val.natAbs) := by
    rw [map_pow,map_pow]
    apply Additive.ofMul.injective
    rw [ofMul_pow,ofMul_pow]
    exact hn
  obtain ⟨u,hu⟩ := (fraction_unit M).erase ht
  exact ⟨z.val.natAbs,u,Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero z.prop),hu⟩

theorem cancel_letter {x y : M} (k : ℕ) (u : M) (hk : 0 < k) (h : u*x^k = u*y^k) :
    letter x = letter y := by
  have hh := congrArg letter h
  rw [letter_mul,letter_mul,letter_pow,letter_pow,add_right_inj] at hh
  exact (smul_right_injective _ (show (k:ℚ) ≠ 0 by exact_mod_cast hk.ne')) hh

#print axioms clear_letter
#print axioms cancel_letter

end WeightProof.Horn

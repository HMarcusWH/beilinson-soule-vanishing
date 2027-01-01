import HornMatrices

/-!
Integral selection of an Adams weight, with no witness required on the input.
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

def sieve (u : Pair F d) (q : ℕ) : ℕ → Pair F d
  | 0 => u
  | i+1 => if q = i+1 then sieve u q i else liftPair (i+1) (sieve u q i)

def denominator (q : ℕ) : ℕ → ℚ
  | 0 => 1
  | i+1 => if q = i+1 then denominator q i else ((2:ℚ)^q - 2^(i+1)) * denominator q i

theorem denominator_nonzero (q m : ℕ) : denominator q m ≠ 0 := by
  induction m with
  | zero => rw [denominator]; exact one_ne_zero
  | succ i ih =>
    rw [denominator]
    split
    · exact ih
    next h => exact mul_ne_zero (power_ne h) ih

theorem sieve_pure {u : Pair F (d+1)} (h : Pure (chain u)) (q m : ℕ) :
    Pure (chain (sieve u q m)) := by
  induction m with
  | zero => exact h
  | succ i ih =>
    rw [sieve]
    split
    · exact ih
    exact pure_step _ ih

theorem sieve_value (u : Pair F d) (q m : ℕ) :
    (output F d).mkQ (chain (sieve u q m)) =
      denominator q m • isolate (onResidue F d) q m ((output F d).mkQ (chain u)) := by
  induction m with
  | zero => rw [sieve,denominator,isolate,LinearMap.id_apply,one_smul]
  | succ i ih =>
    rw [sieve,denominator,isolate]
    split
    · exact ih
    next h =>
      rw [chain_step,map_sub,map_smul,← onResidue_mk,ih,map_smul,LinearMap.smul_apply,
        LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
        ← mul_smul (_ * denominator q i),mul_comm _ (denominator q i),mul_assoc,mul_inv_cancel₀ (power_ne h),mul_one,
        smul_sub,smul_comm (denominator q i)]

theorem residue_isolate (q m : ℕ) (x : K F (d+1)) :
    isolate (onResidue F (d+1)) q m (comparison F d x).val =
      (comparison F d (isolate (Integral.psi F (d+1)) q m x)).val := by
  exact isolate_map ((homology F d).subtype.comp (comparison F d).toLinearMap)
    (fun z => congrArg Subtype.val (comparison_adams z).symm) q m x

#print axioms denominator_nonzero
#print axioms sieve_pure
#print axioms sieve_value
#print axioms residue_isolate

end WeightProof.Horn

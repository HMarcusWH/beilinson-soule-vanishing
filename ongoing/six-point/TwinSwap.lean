import TwinTensor

/-!
The compositum has a canonical involution exchanging its two factors. The double ultrapower itself requires no such automorphism.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Twin

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}


open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

open WeightProof.Newton


open Filter SixPoint.Elimination PatternTransfer AbelianGrowth Compact
local notation "UF" => Filter.hyperfilter ℕ
local notation "𝓤" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {R S : Type} [CommRing R] [CommRing S]


open WeightProof.FieldTest

variable {E K : Type} [Field E] [Field K] {T : Test r n}

open scoped TensorProduct
attribute [local instance] starAlg
attribute [local instance] domain

abbrev Joint (F : Type) [Field F] := FractionRing (Box F)

def view (F : Type) [Field F] : Joint F →+* Star (Star F) :=
  IsFractionRing.lift (g := pair F) (injective F)

def swap (F : Type) [Field F] : Joint F ≃+* Joint F :=
  IsFractionRing.ringEquivOfRingEquiv (Algebra.TensorProduct.comm F (Star F) (Star F)).toRingEquiv

theorem twice (x : Joint F) : swap F (swap F x) = x := (swap F).symm_apply_apply x

def leg (F : Type) [Field F] : Star F →+* Joint F :=
  (algebraMap (Box F) (Joint F)).comp
    (Algebra.TensorProduct.includeRight : Star F →ₐ[F] Box F).toRingHom

theorem first_leg (x : Star F) : view F (leg F x) = left F x := by
  change view F (algebraMap (Box F) _ (1 ⊗ₜ[F] x)) = _
  rw [view,IsFractionRing.lift_algebraMap,pair_apply,map_one,one_mul]

theorem other_leg (x : Star F) : view F (swap F (leg F x)) = right F x := by
  change view F (swap F (algebraMap (Box F) _ (1 ⊗ₜ[F] x))) = _
  rw [swap,IsFractionRing.ringEquivOfRingEquiv_algebraMap,view,IsFractionRing.lift_algebraMap]
  change pair F (x ⊗ₜ[F] 1) = _
  rw [pair_apply,map_one,mul_one]

#print axioms twice
#print axioms first_leg
#print axioms other_leg

end WeightProof.Twin

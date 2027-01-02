import TwinIndependent
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
The tensor of the two copies embeds in the double ultrapower by evaluation on independent indices.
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

local instance twiceAlg (F : Type) [Field F] : Algebra F (Star (Star F)) :=
  ((left F).comp (std F)).toAlgebra

abbrev Box (F : Type) [Field F] := (Star F) ⊗[F] (Star F)

def pair (F : Type) [Field F] : Box F →+* Star (Star F) :=
  let l : Star F →ₐ[F] Star (Star F) := { left F with commutes' := fun _ => rfl }
  let r : Star F →ₐ[F] Star (Star F) := { right F with commutes' := fun _ => rfl }
  (Algebra.TensorProduct.lift r l (fun _ _ => Commute.all ..)).toRingHom

theorem pair_apply (a b : Star F) :
    pair F (a ⊗ₜ[F] b) = right F a * left F b := by
  unfold pair
  dsimp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [Algebra.TensorProduct.lift_tmul]
  rfl

theorem factor_injective [Algebra F K] (p : K ⊗[F] K →+* E)
    (l t : K →+* E) (he : ∀ a b, p (a ⊗ₜ[F] b) = t a * l b)
    (hi : ∀ {ι : Type} {b : ι → K}, LinearIndependent F b → ∀ a : ι →₀ K,
      ∑ i ∈ a.support, t (a i) * l (b i) = 0 → a = 0) : Function.Injective p := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  let b := Module.Basis.ofVectorSpace F K
  let e := TensorProduct.equivFinsuppOfBasisRight (M := K) b
  obtain ⟨a,rfl⟩ := e.symm.surjective z
  intro hz
  have h : a = 0 := by
    apply hi b.linearIndependent
    unfold e at hz
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply,Finsupp.sum,map_sum] at hz
    simp only [he] at hz
    exact hz
  rw [h,map_zero]

theorem injective (F : Type) [Field F] : Function.Injective (pair F) :=
  @factor_injective F _ (Star (Star F)) (Star F) _ _ (starAlg F)
    (pair F) (left F) (right F) pair_apply (fun {_} {_} h => distinguish h)

theorem domain (F : Type) [Field F] : IsDomain (Box F) :=
  Function.Injective.isDomain (pair F) (injective F)

#print axioms pair_apply
#print axioms factor_injective
#print axioms injective
#print axioms domain

end WeightProof.Twin

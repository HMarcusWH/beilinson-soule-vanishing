import Approximation
import Specialize

/-!
# Uniform rational support, uniform integral mass and the fixed-rank test

No homology stability hypothesis occurs in uniform_iff_closed. The further
comparison to stable primitives lists both stability assumptions explicitly.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open Stable PolyRep SixPoint.Elimination

namespace WeightProof.Equivalence

open Growth

variable {d w : ℕ} {u : d ≤ wedgeRank d}

/-- A countable algebraically closed field embeds into an ultraproduct
of finite fields. Apply the test there and specialize the resulting
filling from the larger field back to the original field. -/
theorem closed_of_uniform (h : Uniform u w) (F : Type) [Field F] [IsAlgClosed F] :
    Qualitative u w F := by
  refine Restriction.countable u w ?_ F
  intro k inst cnt
  let _ := Specialize.countable_closure k
  obtain ⟨A, fields, fin, ⟨f⟩⟩ := Approximation.embeds (AlgebraicClosure k)
  intro z a b hw
  have he := Compact.residue_of_uniform h A _ _ _ (Restriction.push_test f hw)
  apply Specialize.boundary ((Compact.embedding A).comp f)
  rw [push_push] at he
  exact he

/-- All four quantifiers matter. Each support budget gets one bound
working simultaneously for all finite fields and all coefficient vectors. -/
theorem uniform_iff_closed (u : d ≤ wedgeRank d) (w : ℕ) :
    Uniform u w ↔ ∀ (F : Type) [Field F] [IsAlgClosed F], Qualitative u w F :=
  ⟨fun h F _ _ => closed_of_uniform h F, Compact.uniform_of_closed⟩

def UniformMass (u : d ≤ wedgeRank d) (w : ℕ) : Prop :=
  ∀ m : ℕ, ∃ B : ℕ, ∀ (F : Type) [Field F] [Finite F] (z : Chain (SquareGL F d)) a b,
    Test u w z a b → InputMass m z a b → FilledMass d B (push (inc F d) z)

theorem uniform_iff_mass (u : d ≤ wedgeRank d) (w : ℕ) :
    Uniform u w ↔ UniformMass u w := by
  constructor
  · intro h m
    obtain ⟨k, hk⟩ := h m
    refine ⟨budget (k+1) (max m (d+2)), fun F _ _ z a b hw hm => ?_⟩
    exact mass_bound_of_support _ _ _ (inc F d) (hk F) hw hm
  · intro h m
    obtain ⟨k, hk⟩ := h (budget m (height d ((d : ℤ) - 2^w)))
    refine ⟨m*k, fun F _ _ z a b hw hm => ?_⟩
    exact support_bound_of_mass _ _ _ (inc F d) (hk F) hw hm

/-- The two fixed-rank comparison inputs. No stability assertion for
finite fields is required. -/
def Comparison (d : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F],
    Function.Bijective (ι d : Stage F d d →ₗ[ℚ] K F d) ∧
    Function.Injective (ι (wedgeRank d) : Stage F d (wedgeRank d) →ₗ[ℚ] K F d)

theorem uniform_iff_vanishing (u : d ≤ wedgeRank d) (w : ℕ) (s : Comparison d) :
    Uniform u w ↔ ∀ (F : Type) [Field F], Vanishes F (w+1) d := by
  rw [uniform_iff_closed]
  constructor
  · intro h F inst
    apply Specialization.reflects F (AlgebraicClosure F)
    obtain ⟨hb, hi⟩ := s (AlgebraicClosure F)
    exact (qualitative_iff u w _ hb hi).mp (h _)
  · intro h F inst ac
    exact (qualitative_iff u w F (s F).1 (s F).2).mpr (h F)

/-- This use of the equivalence is conditional on the diagonal vanishing
and comparison theorems. Neither condition is supplied by compactness. -/
theorem all_weights_of_diagonal
    (s : ∀ w : ℕ, 0 < w → Comparison (2*(w+1)))
    (h : ∀ w : ℕ, 0 < w → ∀ (F : Type) [Field F], Vanishes F (w+1) (2*(w+1))) :
    AllWeights := by
  intro w hw m
  exact eventual_of_uniform (by omega)
    ((uniform_iff_vanishing _ w (s w hw)).mpr (h w hw)) m

#print axioms closed_of_uniform
#print axioms uniform_iff_closed
#print axioms uniform_iff_mass
#print axioms uniform_iff_vanishing
#print axioms all_weights_of_diagonal

end WeightProof.Equivalence

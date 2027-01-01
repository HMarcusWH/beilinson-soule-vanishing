import BasesDual

/-!
The rational group completion of an arbitrary commutative monoid, by generators and relations.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.ConfigK

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


def atomOf (x : M) : M →₀ ℚ := Finsupp.single x 1

def sumLaws (M : Type) [CommMonoid M] : Submodule ℚ (M →₀ ℚ) :=
  Submodule.span ℚ {v | ∃ x y : M, atomOf (x*y) - (atomOf x + atomOf y) = v}

abbrev Words (M : Type) [CommMonoid M] := (M →₀ ℚ) ⧸ sumLaws M

def letter (x : M) : Words M := (sumLaws M).mkQ (atomOf x)

theorem letter_mul (a b : M) : letter (a*b) = letter a + letter b := by
  rw [← sub_eq_zero,letter,letter,letter,← map_add,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨_,_,rfl⟩)

theorem letter_unit (M : Type) [CommMonoid M] : letter (1 : M) = 0 := by
  have he := letter_mul (1 : M) 1
  rw [one_mul] at he
  exact (add_left_cancel ((add_zero _).trans he)).symm

def realize (f : M → V) (h : ∀ a b, f (a*b) = f a + f b) : Words M →ₗ[ℚ] V :=
  (sumLaws M).liftQ (Finsupp.linearCombination ℚ f) (by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,b,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,map_add]
    simp [atomOf,h])

theorem realize_letter (f : M → V) (h : ∀ a b, f (a*b) = f a + f b) (x : M) :
    realize f h (letter x) = f x := by
  change Finsupp.linearCombination ℚ f (Finsupp.single x 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

theorem words_ext {f g : Words M →ₗ[ℚ] V} (h : ∀ x, f (letter x) = g (letter x)) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨u,rfl⟩ := (sumLaws M).mkQ_surjective x
  have he : u = ∑ m ∈ u.support, u m • atomOf m := by
    simpa [atomOf,Finsupp.smul_single,Finsupp.sum] using (Finsupp.sum_single u).symm
  rw [he]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun m _ => congrArg (u m • ·) (h m)

def transport (f : M →* N) : Words M →ₗ[ℚ] Words N :=
  realize (fun a => letter (f a)) (fun a b => by rw [map_mul,letter_mul])

theorem transport_letter (f : M →* N) (a : M) :
    transport f (letter a) = letter (f a) := realize_letter _ _ _

#print axioms letter_mul
#print axioms letter_unit
#print axioms realize_letter
#print axioms words_ext
#print axioms transport_letter

end WeightProof.ConfigK

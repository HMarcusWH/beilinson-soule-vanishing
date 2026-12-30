module

public import WeightProof.One
public import WeightProof.Algebraic
public import WeightProof.Tensor

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof

/-!
Statement of rational Beilinson–Soulé vanishing in the stable primitive
model for all fields. The universal statement is defined and reduced
to a chain test. Vanishing is proved in the cases explicitly listed below.
-/

open Certificates

def Vanishes (R : Type) [CommRing R] (q d : ℕ) : Prop :=
  (Integral.object R d).motivic q = ⊥

def BeilinsonSoule : Prop :=
  ∀ (F : Type) [Field F] (q d : ℕ), 0 < q → 2*q ≤ d → Vanishes F q d

theorem certificate_iff (R : Type) [CommRing R] (q d lower : ℕ) :
    Test (PolyRep.operations R) d q lower ↔ Vanishes R q d :=
  test_iff (Integral.object R d) q lower

theorem all_fields_iff : BeilinsonSoule ↔ ChainVanishing := by
  constructor
  · intro h F _ q d hq hd
    exact (certificate_iff F q d d).mpr (h F q d hq hd)
  · intro h F _ q d hq hd
    exact (certificate_iff F q d d).mp (h F q d hq hd)

theorem weight_one_vanishes (R : Type) [CommRing R] [Algebra ℚ R]
    (d : ℕ) (hd : 2 ≤ d) : Vanishes R 1 d :=
  (certificate_iff R 1 d d).mp ((chain_iff R 1 d).mpr (weight_one R d hd))

theorem integral_vanishes (k : Type) [CommRing k] [Finite k]
    (R : Type) [CommRing R] [Algebra k R] [Algebra.IsIntegral k R]
    (q d : ℕ) (hd : 0 < d) : Vanishes R q d :=
  (certificate_iff R q d d).mp (integral_test k R hd q d)

theorem finite_vanishes (R : Type) [CommRing R] [Finite R]
    (q d : ℕ) (hd : 0 < d) : Vanishes R q d :=
  (certificate_iff R q d d).mp (finite_ring_test R hd q d)

theorem integral_zero (k : Type) [CommRing k] [Finite k]
    (R : Type) [CommRing R] [Algebra k R] [Algebra.IsIntegral k R]
    (d : ℕ) (hd : 0 < d) (x : Stable.K R d) : x = 0 := by
  obtain ⟨n,_,y,rfl⟩ := Stable.cover 0 x
  rw [locally_finite_zero (locally_finite_GL k n) hd y, map_zero]

end WeightProof

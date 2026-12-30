module

public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import WeightProof.Descent
public import WeightProof.Transfer

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof.Specialization

/-!
Rational injectivity for every nonzero algebra over a field.
Only one finite type subalgebra and one of its closed points are
needed to test nullity of an individual stable class.
-/

open Stable Change Certificates
open scoped Classical

variable {F A : Type} [Field F] [CommRing A] [Nontrivial A] [Algebra F A]
    {d n q : ℕ}

theorem finite_type (F A : Type) [Field F] [CommRing A] [Nontrivial A]
    [Algebra F A] [Algebra.FiniteType F A] (d : ℕ) :
    Function.Injective (stable (algebraMap F A) d) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field m
  let _ := finite_of_finite_type_of_isJacobsonRing F (A ⧸ m)
  let u := (Algebra.leftMulMatrix (Module.finBasis F (A ⧸ m))).comp (Ideal.Quotient.mkₐ F m)
  exact Transfer.faithful u Module.finrank_pos d

theorem on_class {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (z : Primitive (SquareGL R n) d) :
    stable f d ((Integral.object R d).cls n z) =
    (Integral.object S d).cls n (onCycles f d n z) :=
  on_ι f (pcl d z)

theorem reflect_fits (z : Primitive (SquareGL F n) d)
    (h : FitsAfterPadding (PolyRep.operations A) (onCycles (algebraMap F A) d n z)) :
    FitsAfterPadding (PolyRep.operations F) z := by
  obtain ⟨T,ht⟩ := Bounded.padded_lift _ h
  let B := Algebra.adjoin F (T : Set A)
  let _ : Algebra.FiniteType F B := Algebra.FiniteType.adjoin_of_finite T.finite_toSet
  have eq : onCycles B.toSubring.subtype d n (onCycles (algebraMap F B) d n z) =
      onCycles (algebraMap F A) d n z := by
    apply Subtype.ext
    rw [onCycles_val,onCycles_val,onCycles_val,push_push]
    rfl
  have hb : FitsAfterPadding (PolyRep.operations B) (onCycles (algebraMap F B) d n z) :=
    ht B.toSubring (fun _ hx => Algebra.subset_adjoin hx) _ eq
  apply (fits_iff (Integral.object F d) z).mpr
  apply finite_type F B d
  refine (on_class (algebraMap F B) z).trans ?_
  exact ((fits_iff (Integral.object B d) _).mp hb).trans (map_zero (stable (algebraMap F B) d)).symm

theorem injective (F A : Type) [Field F] [CommRing A] [Nontrivial A]
    [Algebra F A] (d : ℕ) :
    Function.Injective (stable (algebraMap F A) d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨r,_,y,rfl⟩ := cover 0 x
  obtain ⟨z,rfl⟩ := pcl_surj d y
  change stable (algebraMap F A) d ((Integral.object F d).cls r z) = 0 at hx
  rw [on_class] at hx
  apply (fits_iff (Integral.object F d) z).mp
  exact reflect_fits z ((fits_iff (Integral.object A d) _).mpr hx)

theorem reflects (F A : Type) [Field F] [CommRing A] [Nontrivial A]
    [Algebra F A] (hA : Vanishes A q d) : Vanishes F q d := by
  rw [← certificate_iff F q d d]
  intro n hn x hx
  apply reflect_fits (A:=A) x
  exact (certificate_iff A q d d).mpr hA n hn _ (fits_defect (algebraMap F A) q x hx)

/-- It suffices to treat the algebraic closures of finitely generated fields. -/
theorem closure_iff (q d : ℕ) :
    (∀ (F : Type) [Field F], Vanishes F q d) ↔
    (∀ (F : Type) [Field F], Bounded.Generated F → Vanishes (AlgebraicClosure F) q d) := by
  refine ⟨fun h F _ _ => h _, fun h => ?_⟩
  apply (Bounded.generated_iff q d).mp
  intro F _ hf
  exact reflects F (AlgebraicClosure F) (h F hf)

theorem closure_all :
    BeilinsonSoule ↔ ∀ (F : Type) [Field F], Bounded.Generated F →
      ∀ q d : ℕ, 0 < q → 2*q ≤ d → Vanishes (AlgebraicClosure F) q d := by
  refine ⟨fun h F _ _ => h _,fun h F _ q d hq hd => ?_⟩
  exact (closure_iff q d).mpr (fun E _ he => h E he q d hq hd) F

end WeightProof.Specialization

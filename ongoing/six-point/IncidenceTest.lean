import IncidenceOpen

/-!
For each ordinary cycle, one symbolic boundary identity over a presented ring and one split residue calculation suffice. This file does not assume the existence of these data.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.AbelianGrowth WeightProof.PatternTransfer
open Filter SixPoint.Elimination
open scoped Classical

open Matrix MvPolynomial

namespace WeightProof.Incidence

variable {S : Type} [CommRing S] {I : Ideal S} {k d m n : ℕ}
variable {ι κ μ : Type} {x a h : ι → S}


open WeightProof.Jets WeightProof.FieldTest Bounded WeightProof.BoundaryDegree

theorem tower [IsDomain S] [Algebra.FiniteType ℤ S] {z : Chain (SquareGL S n)}
    (h : SmoothWitness z d) : OneTower z d := by
  obtain ⟨I,hI,e,c,b,p,B,a,U,V,hB,hs,hp,v,hv,he⟩ := h
  let _ := Algebra.FiniteType.isNoetherianRing ℤ S
  let _ := Ideal.Quotient.field I
  have : Finite (S ⧸ I) := @finite_field (S ⧸ I) _ (Algebra.FiniteType.quotient ℤ I)
  have hc := fixed_cost (m := v.support.card) (z := z) (d := d) hB hs hp ⟨v,hv,he,le_rfl⟩
  exact ⟨I,hI,finite_power I,_,(Eventually.of_forall hc).frequently⟩

variable {r : ℕ} {T : Test r n}

def SmoothTest (T : Test r n) (d : ℕ) : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra.FiniteType ℤ A],
    ∀ x ∈ Cycle (special A r) d, SmoothWitness (T.out A x) d

theorem of_fields (h : Universal T d) : SmoothTest T d := by
  intro A _ _ _ x hx
  apply of_generic
  rw [Test.commute]
  exact h _ _ (push_cycle _ hx)

theorem local_test (h : SmoothTest T d) : LocalTest T d := by
  intro A _ _ _ x hx
  exact tower (h A x hx)

theorem all_iff : BeilinsonSoule ↔ Require SmoothTest :=
  ⟨fun h => require_map (fun _ hu => of_fields hu) (universal h),
   fun h => Jets.all_iff.mpr (require_map (fun _ hu => local_test hu) h)⟩

#print axioms tower
#print axioms of_fields
#print axioms local_test
#print axioms all_iff

end WeightProof.Incidence

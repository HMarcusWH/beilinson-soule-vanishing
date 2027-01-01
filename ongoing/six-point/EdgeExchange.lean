import EdgeTests
import TwinCircuits

/-!
Single-degree versions of the two-copy, sparse-family and finite dependence criteria.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.BoundaryDegree

open PolyRep Stable WeightProof.Integral WeightProof.Grid WeightProof.Polar
variable {F : Type} [Field F]


variable {G H : Type} [Group G] [Group H] {d w n m p q : ℕ}

open WeightProof.OneCycle WeightProof.Frame WeightProof.Newton Matrix

open WeightProof.FieldTest

variable {r : ℕ} {T : Test r n}

open WeightProof.Twin WeightProof.Spread

theorem of_check (h : Require Check) : BeilinsonSoule := by
  apply Pole.edge_iff.mpr
  intro E inst w hw
  by_cases hh : 3 ≤ w
  · refine (Specialization.closure_iff _ _).mpr ?_ E
    intro k i hk
    let _ := Restriction.generated_countable hk
    let _ := Specialize.countable_closure k
    exact (special_iff (by omega) (by omega)).mpr
      (arithmetic _ (h.2 w hh) (fun p _ => ground_newton p (by omega) (by omega)))
  obtain rfl : w=2 := by omega
  exact Twin.four_iff.mpr h.1 E

theorem check_iff : BeilinsonSoule ↔ Require Check :=
  ⟨fun h => require_map (fun _ hu => of_all_fields hu) (universal h), of_check⟩

theorem circuits_iff : BeilinsonSoule ↔ Require Compare :=
  ⟨fun h => require_map (fun _ hu => compare_all hu) (universal h),
   fun h => of_check (require_map (fun hd hu => of_compare hd hu) h)⟩

theorem sparse_iff : BeilinsonSoule ↔ Require Sparse :=
  ⟨fun h => require_map (fun _ hu => sparse hu) (universal h),
   fun h => of_check (require_map (fun _ hu => of_sparse hu) h)⟩

theorem rank_iff :
    BeilinsonSoule ↔ Require Ground ∧ Require (Every RankBound) := by
  constructor
  · intro h
    exact ⟨require_map (fun _ hu => hu _) (universal h),
      require_map (fun _ hu m => uniform_rank (hu m)) (uniform_iff.mp h)⟩
  rintro ⟨hg,h⟩
  exact of_check ⟨of_rank hg.1 h.1,fun w hw => of_rank (hg.2 w hw) (h.2 w hw)⟩

#print axioms of_check
#print axioms check_iff
#print axioms circuits_iff
#print axioms sparse_iff
#print axioms rank_iff

end WeightProof.BoundaryDegree

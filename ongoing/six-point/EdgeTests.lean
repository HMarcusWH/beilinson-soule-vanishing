import EdgeSurjection
import SpreadRank

/-!
The complete stable primitive statement needs just one degree per weight. The higher tests are unconditional at each weight.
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

def Universal (T : Test r n) (d : ℕ) :=
  ∀ (L : Type) [Field L], Solves T L d

def Closures (T : Test r n) (d : ℕ) :=
  ∀ (k : Type) [Field k], Bounded.Generated k → Solves T (AlgebraicClosure k) d

def Require (R : ∀ {r n}, Test r n → ℕ → Prop) : Prop :=
  R square 4 ∧ ∀ w, 3 ≤ w → R (newton (2*w-1) (2*w) w) (2*w)

theorem require_map {R S : ∀ {r n}, Test r n → ℕ → Prop}
    (h : ∀ {r n} {T : Test r n} {d}, 0 < d → R T d → S T d) (u : Require R) :
    Require S :=
  ⟨h (by decide) u.1,fun w hw => h (by omega) (u.2 w hw)⟩

theorem universal (h : BeilinsonSoule) : Require Universal := by
  constructor
  · intro E _
    exact square_solves (h E 2 4 (by decide) (by decide))
  intro w hw E _
  exact newton_solves (by omega) (by omega) (h E w _ (by omega) le_rfl)

theorem of_closures (h : Require Closures) : BeilinsonSoule := by
  apply Pole.edge_iff.mpr
  intro E inst w hw
  refine (Specialization.closure_iff _ _).mpr ?_ E
  intro k i hk
  by_cases hh : 3 ≤ w
  · exact (special_iff (by omega) (by omega)).mpr (h.2 w hh k hk)
  obtain rfl : w=2 := by omega
  exact (square_iff _).mpr (h.1 k hk)

theorem all_iff : BeilinsonSoule ↔ Require Closures :=
  ⟨fun h => require_map (fun _ hu _ _ _ => hu _) (universal h), of_closures⟩

theorem universal_iff : BeilinsonSoule ↔ Require Universal :=
  ⟨universal,fun h => of_closures (require_map (fun _ hu _ _ _ => hu _) h)⟩

def Every (R : ∀ {r n}, Test r n → ℕ → ℕ → Prop) (T : Test r n) (d : ℕ) := ∀ m, R T d m

theorem uniform_iff : BeilinsonSoule ↔ Require (Every Uniform) :=
  ⟨fun h => require_map (fun _ hu => uniform hu) (universal h),
   fun h => of_closures (require_map (fun hd hu =>
     solve_generated hd (fun m => limited (hu m))) h)⟩

theorem finite_iff : BeilinsonSoule ↔ Require (Every Limited) :=
  ⟨fun h => require_map (fun _ hu m => limited (hu m)) (uniform_iff.mp h),
   fun h => of_closures (require_map (fun hd hu => solve_generated hd hu) h)⟩

theorem exact_iff : BeilinsonSoule ↔ Require (Every FiniteCost) := by
  constructor
  · intro h
    have hh := finite_only (all_uniform h)
    exact ⟨hh.1,fun w hw => hh.2 w (2*w) (by omega) le_rfl (by omega)⟩
  intro h
  exact finite_iff.mpr (require_map (fun _ hu m => finite_limited (hu m)) h)

#print axioms require_map
#print axioms universal
#print axioms of_closures
#print axioms all_iff
#print axioms universal_iff
#print axioms uniform_iff
#print axioms finite_iff
#print axioms exact_iff

end WeightProof.BoundaryDegree

import TwoChain

/-!
Separate the ordinary two-term problem in degree four and the surviving configuration tests from degree five onwards.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.TwoCircuits

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}


open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

open WeightProof.Newton

def Four : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k → TwoTerm.Test (AlgebraicClosure k)

def Higher : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k →
    ∀ w d n m, 2 ≤ w → 2*w ≤ d → 5 ≤ d → n < d →
      ∀ x : Cycle (SGroup (AlgebraicClosure k) n) d, SingleCircuits.Residual w m x →
        PaintCircuits.Present w x → RayCircuits.Qualifies x → (result w x).val ∈ Boundary _ d

theorem four_iff : (∀ (F : Type) [Field F], Vanishes F 2 4) ↔ Four := by
  constructor
  · intro h k _ _
    exact (TwoTerm.four_iff _).mp (h _)
  intro h
  exact (Specialization.closure_iff _ _).mpr fun k _ hk => (TwoTerm.four_iff _).mpr (h k hk)

theorem all_iff : BeilinsonSoule ↔ Four ∧ Higher := by
  constructor
  · intro h
    exact ⟨four_iff.mp (fun F _ => h F 2 4 (by decide) (by decide)),
      fun k _ hk w d n m hw hd _ hn => (RayCircuits.all_iff.mp h) k hk w d n m hw hd hn⟩
  rintro ⟨h,g⟩
  apply PlaneCircuits.all_iff.mpr
  intro k inst hk w d n m hw hd hn he
  by_cases hl : 5 ≤ d
  · exact g k hk w d n m hw hd hl hn
  obtain ⟨rfl,rfl,rfl⟩ : d = 4 ∧ w = 2 ∧ n = 2 := by omega
  exact (Plane.test_two_iff _).mp ((TwoTerm.four_iff _).mpr (h k hk)) m

#print axioms four_iff
#print axioms all_iff

end WeightProof.TwoCircuits

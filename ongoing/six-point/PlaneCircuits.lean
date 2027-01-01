import PlaneRank

/-!
Eliminate the remaining rank-three branch in degree four and retain only the necessary first ranks elsewhere.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.PlaneCircuits

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}


open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

open WeightProof.Newton

def Remaining : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k →
    ∀ w d n m, 2 ≤ w → 2*w ≤ d → n < d → (d = 4 → n = 2) →
      ∀ x : Cycle (SGroup (AlgebraicClosure k) n) d, SingleCircuits.Residual w m x →
        PaintCircuits.Present w x → RayCircuits.Qualifies x → (result w x).val ∈ Boundary _ d

theorem all_iff : BeilinsonSoule ↔ Remaining := by
  rw [RayCircuits.all_iff]
  refine ⟨fun h k _ hk w d n m hw hd hn _ => h k hk w d n m hw hd hn,?_⟩
  intro h k inst hk w d n m hw hd hn x hx hp hq
  by_cases he : d = 4 → n = 2
  · exact h k hk w d n m hw hd hn he x hx hp hq
  have hr := hx.rank
  obtain ⟨rfl,rfl,rfl⟩ : d = 4 ∧ w = 2 ∧ n = 3 := by omega
  exact Plane.test_three _ _ x hx hp hq

theorem projective_four
    (h : ∀ (k : Type) [Field k], Bounded.Generated k → Rays.Projective (AlgebraicClosure k) 4)
    (F : Type) [Field F] : Vanishes F 2 4 :=
  (Specialization.closure_iff _ _).mpr (fun k _ hk => Plane.projective_suffices (h k hk)) F

#print axioms all_iff
#print axioms projective_four

end WeightProof.PlaneCircuits

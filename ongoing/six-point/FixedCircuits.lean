import FrameEndpoint
import PolarCircuits

/-!
The fully restricted circuit test with all three matrix ranks fixed
in advance. No higher output rank or larger exterior witness is required.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget PolyRep Stable SixPoint.Elimination
open WeightProof
open scoped Classical

namespace WeightProof.FixedCircuits

open WeightProof.Torus WeightProof.Anchor WeightProof.Polar SixPoint.Diagonal

open StablePencil WitnessTransfer Stages SubgroupLayers


open WeightProof.Frame WeightProof.PolarCircuits

variable {F : Type} [Field F] {w d r n m : ℕ}


def input (w d : ℕ) := max 7 (max (d+1) (2^w+2))

def witness (w d : ℕ) := max (input w d) (wedgeRank (input w d))

theorem input_gt (w d : ℕ) : d < input w d :=
  show d+1 ≤ input w d from le_trans (le_max_left _ _) (le_max_right _ _)

theorem input_large (w d : ℕ) : Stages.Large w d (input w d) :=
  ⟨le_max_left _ _,(input_gt _ _).le,le_trans (le_max_right _ _) (le_max_right _ _)⟩

def Fits (w d : ℕ) (u : input w d ≤ witness w d)
    (v : wedgeRank (input w d) ≤ witness w d) (F : Type) [Field F] : Prop :=
  ∀ m z a b, FullCircuits.Data d u v w m F (z,a,b) →
    PolarCircuits.Residual F d (w+1) (liftWedge _ v) (SquareGL.pad _ u)
      ((input w d : ℤ) - 2^w) z a b → z ∈ Boundary _ d

def Remaining : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k →
    ∀ w d, 0 < w → 2*(w+1) ≤ d →
      Fits w d (le_max_left _ _) (le_max_right _ _) (AlgebraicClosure k)

theorem clears_first [Infinite F] [IsAlgClosed F] (hw : 0 < w) (hd : 2*(w+1) ≤ d)
    (he' : Earlier F (w+1)) (h : Fits w d (le_max_left _ _) (le_max_right _ _) F) :
    Vanishes F (w+1) d := by
  let u : input w d ≤ witness w d := le_max_left _ _
  let v : wedgeRank (input w d) ≤ witness w d := le_max_right _ _
  have hr := input_large w d
  apply (rank_test (by omega : 0 < d) hr.2.1 ((input_gt w d).trans_le u) u v w).mpr
  intro z a b ht
  obtain ⟨x,y,t,hx,hclean,hsep,hsep',hfree,eb⟩ := Avoid.reduce _ u v hr.1 ht
  obtain ⟨T, g, f, _, hg, he⟩ := decompose_inside hx le_rfl
  have eq := congrArg Prod.fst he
  simp only [Prod.fst_sum, Prod.smul_fst] at eq
  rw [← sub_add_cancel z x]
  refine (stableKernel _ d (input w d)).add_mem (boundary_kernel eb) ?_
  rw [eq]
  refine (stableKernel _ d (input w d)).sum_mem fun i hi => (stableKernel _ d (input w d)).smul_mem _ ?_
  obtain ⟨hg', hz, ha, hb⟩ := hg i hi
  by_contra hn
  have hn' := FullCircuits.necessary (by omega) hr hg' (FreshCircuits.mono hclean hz ha hb)
    (fun s hs => hsep s (hz hs)) (fun s hs => hsep' s (hz hs)) (fun s hs => hfree s (hb hs)) hn
  exact hn (boundary_kernel (h _ _ _ _ hg'
    (PolarCircuits.necessary hd (by omega) hr hg'.1 he' hn' hn)))

theorem first_suffices (h : Remaining) (k : Type) [Field k] (hk : Bounded.Generated k)
    (q : ℕ) : ∀ d, 0 < q → 2*q ≤ d → Vanishes (AlgebraicClosure k) q d := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro d hq hd
    cases q with
    | zero => omega
    | succ w =>
      by_cases hw : 0 < w
      · exact clears_first hw hd (fun i p hi hil hp => ih i hil p hi hp) (h k hk w d hw hd)
      have hh : w = 0 := by omega
      subst w
      exact weight_one_field _ _ hd

theorem all_iff : BeilinsonSoule ↔ Remaining := by
  constructor
  · intro h k inst hk w d hw hd m z a b hg _
    exact (closed_test (by omega : 0 < d) (input_gt w d) (le_max_left _ _)
      (le_max_right _ _) w).mp (h _ _ _ (by omega) hd) z a b hg.1
  intro h F inst w d hw hd
  exact (Specialization.closure_iff _ _).mpr (fun k _ hk => first_suffices h k hk w d hw hd) F

#print axioms input_gt
#print axioms input_large
#print axioms clears_first
#print axioms first_suffices
#print axioms all_iff

end WeightProof.FixedCircuits

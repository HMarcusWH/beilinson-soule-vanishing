import PoleInjection
import RankCircuit

/-!
It suffices to test degree twice the weight. No lower-weight assumption is used.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pole

open WeightProof.Socket WeightProof.Pass
variable {F : Type} [Field F]


open WeightProof.Grid WeightProof.Polar WeightProof.Integral Stable

variable {G H L : Type} [Group G] [Group H] [Group L] {p q d m : ℕ}


def AtEdge : Prop := ∀ (E : Type) [Field E] (w : ℕ), 2 ≤ w → Vanishes E w (2*w)

theorem from_edge (h : AtEdge) (r : ℕ) {w : ℕ} (hw : 2 ≤ w)
    (e : d = 2*w+r) : Vanishes F w d := by
  induction r generalizing F w d with
  | zero =>
    rw [e,Nat.add_zero]
    exact h F _ hw
  | succ r ih =>
    rcases finite_or_infinite F with hf|hf
    · exact finite_vanishes F w d (by omega)
    exact lower_degree (by omega) (ih (by omega) (by omega))

theorem edge_iff : BeilinsonSoule ↔ AtEdge := by
  constructor
  · intro h E _ w hw
    exact h E w (2*w) (by omega) le_rfl
  intro h E inst w d hw hd
  by_cases hh : 2 ≤ w
  · exact from_edge h (d-2*w) hh (by omega)
  obtain rfl : w=1 := by omega
  exact weight_one_field E d hd

open WeightProof.Newton WeightProof.OneCycle

def Ordinary : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k → ∀ w, 2 ≤ w →
    ∀ x : Bar (AlgebraicClosure k) (2*w) (2*w-1),
      (compact _ (2*w-1) (2*w) w x).val ∈ Boundary _ (2*w)

theorem ordinary_iff : BeilinsonSoule ↔ Ordinary := by
  rw [edge_iff]
  constructor
  · intro h k inst hk w hw
    exact (LowerRanks.lower_rank (by omega : 3 ≤ 2*w) w).mp (h _ _ hw)
  intro h E inst w hw
  exact (Specialization.closure_iff _ _).mpr (fun k _ hk =>
    (LowerRanks.lower_rank (by omega) w).mpr (h k hk w hw)) E

#print axioms from_edge
#print axioms edge_iff
#print axioms ordinary_iff

end WeightProof.Pole

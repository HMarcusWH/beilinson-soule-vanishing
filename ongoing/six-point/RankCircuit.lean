import RankSymbol
import NewtonCircuit

/-!
The maximum ordinary input rank is d−1. For the residual circuit formulation use only special linear groups of rank w ≤ n < d.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.LowerRanks

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}


open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

open WeightProof.Newton

theorem lower_rank [Infinite F] (hd : 3 ≤ d) (w : ℕ) :
    Vanishes F w d ↔
      ∀ x : Bar F d (d-1), (compact F (d-1) d w x).val ∈ Boundary _ d := by
  have hp : 0 < d := by omega
  have hn : 2 ≤ d-1 := by omega
  constructor
  · intro h x
    exact (compact_iff hp hn w x).mpr
      ((target_iff hp w _).mp ((vanishes_iff hp w).mp h _ x))
  intro h
  by_contra ht
  obtain ⟨n,hx⟩ := (seen_iff hp).mp ht
  obtain ⟨y,hy⟩ := seen_lower (by omega) hx
  obtain ⟨z,rfl⟩ := cl_surj d y
  exact hy ((compact_iff hp hn w _).mp (h z))

def Simple : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k →
    ∀ w d, 2 ≤ w → 2*w ≤ d →
      ∀ x : Bar (AlgebraicClosure k) d (d-1), (compact _ (d-1) d w x).val ∈ Boundary _ d

theorem simple_iff : BeilinsonSoule ↔ Simple := by
  constructor
  · intro h k _ _ w d hw hd
    exact (lower_rank (by omega) w).mp (h _ _ _ (by omega) hd)
  intro h
  apply weights_ge_two_iff.mpr
  intro F inst w d hw hd
  exact (Specialization.closure_iff _ _).mpr (fun k _ hk =>
    (lower_rank (by omega) w).mpr (h k hk w d hw hd)) F

def Remaining : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k →
    ∀ w d n m, 2 ≤ w → 2*w ≤ d → n < d →
      ∀ x : Cycle (SGroup (AlgebraicClosure k) n) d, SingleCircuits.Residual w m x →
        (result w x).val ∈ Boundary _ d

theorem all_iff : BeilinsonSoule ↔ Remaining := by
  rw [SingleCircuits.all_iff]
  constructor
  · intro h k inst hk w d n m hw hd hn x hx
    have hr := hx.rank
    exact (result_iff (by omega) (by omega) w x).mpr
      ((SingleCircuits.output_iff (by omega) _ x).mp (h k hk w d n m hw hd x hx))
  intro h k inst hk w d n m hw hd x hx
  rw [SingleCircuits.output_iff (by omega)]
  by_contra hn
  have hr := hx.rank
  have hle := first_lt (by omega) hx.first (seen_rep hn)
  exact hn ((result_iff (by omega) (by omega) w x).mp (h k hk w d n m hw hd hle x hx))

#print axioms lower_rank
#print axioms simple_iff
#print axioms all_iff

end WeightProof.LowerRanks

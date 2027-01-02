import OneFixed
import SingleCircuits

/-!
The one-cycle test over a bounded range of matrix ranks, with
an explicit output and no existential padding parameter.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.SingleRanks

open WeightProof.Polar WeightProof.Cone WeightProof.OneCycle

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {w : ℕ}

def result (w : ℕ) (x : Cycle (SGroup F n) d) : Bar F d (smallRank F d n) :=
  small F d n w (pushCycle d (SGroup F n).subtype x)

theorem result_size (w : ℕ) (x : Cycle (SGroup F n) d) :
    size (result w x) ≤ 6^(d-1)*x.val.support.card :=
  (small_size w _).trans (Nat.mul_le_mul_left _ (map_bound _ _))

theorem result_iff [Infinite F] (hw : 0 < w) (hle : w ≤ d) (hn : 2 ≤ n)
    (x : Cycle (SGroup F n) d) :
    (result w x).val ∈ Boundary _ d ↔ detect w (SGroup F n).subtype (cl d x) = 0 := by
  rw [result,small_iff hw hle hn,← fwd_cl,detect_comp,MonoidHom.id_comp]

def Simple : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k →
    ∀ w d, 2 ≤ w → 2*w ≤ d →
      ∀ x : Bar (AlgebraicClosure k) d d, (small _ d d w x).val ∈ Boundary _ d

theorem simple_iff : BeilinsonSoule ↔ Simple := by
  constructor
  · intro h k _ _ w d hw hd
    exact (one_rank (by omega) (by omega : 0 < w) (by omega)).mp (h _ _ _ (by omega) hd)
  intro h
  apply weights_ge_two_iff.mpr
  intro F inst w d hw hd
  exact (Specialization.closure_iff _ _).mpr (fun k _ hk =>
    (one_rank (by omega) (by omega) (by omega)).mpr (h k hk w d hw hd)) F

def Remaining : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k →
    ∀ w d n m, 2 ≤ w → 2*w ≤ d → n ≤ d →
      ∀ x : Cycle (SGroup (AlgebraicClosure k) n) d, SingleCircuits.Residual w m x →
        (result w x).val ∈ Boundary _ d

theorem all_iff : BeilinsonSoule ↔ Remaining := by
  rw [SingleCircuits.all_iff]
  constructor
  · intro h k inst hk w d n m hw hd hn x hx
    have hr := hx.rank
    exact (result_iff (by omega) (by omega) (by omega) x).mpr
      ((SingleCircuits.output_iff (by omega) _ x).mp (h k hk w d n m hw hd x hx))
  intro h k inst hk w d n m hw hd x hx
  rw [SingleCircuits.output_iff (by omega)]
  by_contra hn
  have hr := hx.rank
  have hle := first_le_degree (by omega) hx.first (seen_rep hn)
  exact hn ((result_iff (by omega) (by omega) (by omega) x).mp (h k hk w d n m hw hd hle x hx))

#print axioms result_size
#print axioms result_iff
#print axioms simple_iff
#print axioms all_iff

end WeightProof.SingleRanks

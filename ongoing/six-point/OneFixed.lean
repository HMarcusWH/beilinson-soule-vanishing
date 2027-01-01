import OneShort
import OneRank

/-!
For infinite fields the shortened target is a boundary in its
stated rank exactly when the ordinary input has zero weight detection.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.OneCycle

open WeightProof.Polar WeightProof.Cone

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


open WeightProof.Frame

variable {w : ℕ}

theorem dies_fixed [Infinite F] (hd : 0 < d) (hn : d < n) (x : Bar F d n) :
    Dies x ↔ x.val ∈ Boundary _ d := by
  rw [dies_iff,stable,LinearMap.comp_apply,map_eq_zero_iff _ (stable_inj hd hn),cl_zero]

theorem rank_above (F : Type) [Field F] (hd : 0 < d) (hn : 2 ≤ n) :
    d < smallRank F d n := by
  rw [small_rank]
  have h : d ≤ 2^(d-1) := by
    have hh := Nat.lt_two_pow_self (n := d-1)
    omega
  have he : 1 < n^(2^(d-1)) := one_lt_pow₀ (by omega) (by positivity)
  exact lt_of_le_of_lt h (by nlinarith)

theorem small_iff [Infinite F] (hw : 0 < w) (hle : w ≤ d) (hn : 2 ≤ n)
    (x : Bar F d n) :
    (small F d n w x).val ∈ Boundary _ d ↔ detect w (MonoidHom.id _) (cl d x) = 0 := by
  have hd := hw.trans_le hle
  rw [← dies_fixed hd (rank_above F hd hn),dies_iff,small_stable w hw hle,projected_id,
    map_eq_zero_iff _ prim_injective,detect_apply]
  exact (pick_iff (absolute_band hd _)).symm

theorem seen_below [Infinite F] (hd : 0 < d) (hn : d ≤ n) (hs : Seen F d m w) :
    Seen F d m n := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := lift_to_rank hd hn x
  refine ⟨y,?_⟩
  rw [detect_apply,symbol_apply,fwd_id,hy]
  rwa [detect_apply,symbol_apply,fwd_id] at hx

theorem first_le_degree [Infinite F] (hd : 0 < d)
    (hm : First F d w n) (hs : Seen F d w n) : n ≤ d :=
  le_of_not_gt fun h => hm d h (seen_below hd le_rfl hs)

theorem one_rank [Infinite F] (hd : 2 ≤ d) (hw : 0 < w) (hle : w ≤ d) :
    Vanishes F w d ↔
      ∀ x : Bar F d d, (small F d d w x).val ∈ Boundary _ d := by
  have hp : 0 < d := by omega
  constructor
  · intro h x
    exact (small_iff hw hle hd _).mpr
      ((target_iff hp w _).mp ((vanishes_iff hp w).mp h d x))
  intro h
  by_contra hn
  obtain ⟨n,hx⟩ := (seen_iff hp).mp hn
  obtain ⟨y,hy⟩ := seen_below hp le_rfl hx
  obtain ⟨z,rfl⟩ := cl_surj d y
  exact hy ((small_iff hw hle hd _).mp (h z))

#print axioms dies_fixed
#print axioms rank_above
#print axioms small_iff
#print axioms seen_below
#print axioms first_le_degree
#print axioms one_rank

end WeightProof.OneCycle

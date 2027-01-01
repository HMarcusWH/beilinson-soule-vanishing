import Tensor
import Progression
import Abelian
import Elimination
import Threshold
import WeightProof.Specialization

/-!
The actual support problem of Stable.md §§1–2. The parameter w is the
weight minus one. For the all-weight test put d = 2*(w+1) with w positive.
Counting is on rational chains after collecting terms.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open PolyRep Stable SixPoint.Elimination
open scoped Classical

namespace WeightProof.Growth

variable {d w m : ℕ}

theorem rank_le (hd : 3 ≤ d) : d ≤ wedgeRank d := by
  let f : Fin d → WedgeIndex d := fun i =>
    if h : i.val + 1 < d then
      ⟨(⟨0, by omega⟩, ⟨i.val + 1, h⟩), Nat.succ_pos _⟩
    else ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), by exact Nat.lt_succ_self _⟩
  have inj : Function.Injective f := by
    intro i j h
    have e := congrArg (fun x : WedgeIndex d => (x.val.1.val, x.val.2.val)) h
    apply Fin.ext
    unfold f at e
    split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj


abbrev Test {R : Type} [CommRing R] (u : d ≤ wedgeRank d) (w : ℕ) :=
  Witness d ((wedge d).gl R) (SquareGL.pad R u) ((d : ℤ) - 2^w)

abbrev inc (F : Type) [Field F] (d : ℕ) :=
  SquareGL.map (algebraMap F (AlgebraicClosure F)) d

/-- Uniform support at one rank and fixed weight, with both witnesses. -/
def Uniform (u : d ≤ wedgeRank d) (w : ℕ) : Prop :=
  ∀ m : ℕ, ∃ B : ℕ, ∀ (F : Type) [Field F] [Finite F] (z : Chain (SquareGL F d)) a b,
    Test u w z a b → z.support.card + a.support.card + b.support.card ≤ m →
    Filled d B (push (inc F d) z)

def Within {F : Type} [Field F] (d : ℕ) (z : Chain (SquareGL F d)) : Prop :=
  ∃ v ∈ Graded (SquareGL (AlgebraicClosure F) d) (d+1), bd v = push (inc F d) z ∧
    (v.support.card : ℝ) ≤ Real.log (Nat.card F) / (d * Real.log (Real.log (Nat.card F)))

def Logarithmic (u : d ≤ wedgeRank d) (w m : ℕ) : Prop :=
  ∃ Q₀ : ℕ, ∀ (F : Type) [Field F] [Finite F], Q₀ ≤ Nat.card F →
    ∀ (z : Chain (SquareGL F d)) a b, Test u w z a b →
      z.support.card + a.support.card + b.support.card ≤ m → Within d z

def AllWeights : Prop :=
  ∀ (w : ℕ) (_hw : 0 < w) (m : ℕ),
    Logarithmic (d := 2*(w+1)) (rank_le (by omega)) w m

/-- At fixed rank, the qualitative implication used in the compactness step. -/
def Qualitative (u : d ≤ wedgeRank d) (w : ℕ) (F : Type) [Field F] : Prop :=
  ∀ (z : Chain (SquareGL F d)) a b, Test u w z a b → z ∈ Boundary (SquareGL F d) d

theorem qualitative_iff (u : d ≤ wedgeRank d) (w : ℕ) (F : Type) [Field F]
    (hbij : Function.Bijective (ι d : Stage F d d →ₗ[ℚ] K F d))
    (hinj : Function.Injective (ι (wedgeRank d) : Stage F d (wedgeRank d) →ₗ[ℚ] K F d)) :
    Qualitative u w F ↔ Vanishes F (w+1) d := by
  rw [ExteriorWitness.fixed_vanishes_iff u hbij hinj]
  constructor
  · intro h z e
    obtain ⟨a, ha, ea⟩ := z.prop.2
    obtain ⟨b, hb, eb⟩ := e
    refine h _ a b ⟨z.prop.1.1, ha, hb, z.prop.1.2, ea, ?_⟩
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat] using eb
  · rintro h z a b ⟨hz, ha, hb, ec, ea, eb⟩
    have hp : z ∈ Primitive (SquareGL F d) d := ⟨⟨hz, ec⟩, a, ha, ea⟩
    refine h ⟨z, hp⟩ ⟨b, hb, ?_⟩
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat] using eb

theorem extend_fill {F : Type} [Field F] {z : Chain (SquareGL F d)} {B : ℕ}
    (h : Filled d B z) : Filled d B (push (inc F d) z) := by
  obtain ⟨v, hv, e, hc⟩ := h
  exact ⟨push (inc F d) v, push_graded _ hv, (bd_push _ _).trans (congrArg _ e),
    (AbelianGrowth.push_cost _ _).trans hc⟩

theorem eventual_of_uniform {u : d ≤ wedgeRank d} (hd : 0 < d) (h : Uniform u w)
    (m : ℕ) : Logarithmic u w m := by
  obtain ⟨B, hB⟩ := h m
  obtain ⟨Q, hQ⟩ := Threshold.eventual d B hd
  refine ⟨Q, fun F _ _ hsize z a b hw hs => ?_⟩
  obtain ⟨v, hv, e, hc⟩ := hB F z a b hw hs
  exact ⟨v, hv, e, (Nat.cast_le.mpr hc).trans (hQ _ hsize)⟩

/-- The order-independent progression bound and the abelian bound can be
used simultaneously, with one cutoff for all the finite fields. -/
def Restricted {G : Type} [Group G] (d m L : ℕ) (z : Chain G) : Prop :=
  (∃ t, Progression.Covered (raw z) t L) ∨
  (∃ (A : Type) (_ : CommGroup A) (f : A →* G) (x : Chain A) (a : Chain (A × A)),
    x ∈ Cycle A d ∧ a ∈ Graded (A × A) (d+1) ∧ bd a = AbelianGrowth.reduced A x ∧
    x.support.card ≤ m ∧ a.support.card ≤ m ∧ push f x = z) ∨
  (∃ (U : Subgroup G) (_ : Fintype U), Fintype.card U ≤ L ∧
    ∀ s ∈ (raw z).support, ∀ t ∈ (raw z).support, s.core = t.core →
      s.head⁻¹ * t.head ∈ U)

theorem restricted_bound (d m L : ℕ) (hd : 2 ≤ d) :
    ∃ B, ∀ (G : Type) [Group G] (z : Chain G), z ∈ Cycle G d →
      z.support.card ≤ m → Restricted d m L z → Filled d B z := by
  obtain ⟨k, hk⟩ := AbelianGrowth.uniform_image d m hd
  refine ⟨max (Progression.bound d m L) (max k (m*L)), ?_⟩
  intro G _ z hz hm h
  rcases h with ⟨t, ht⟩ | ⟨A, inst, f, x, a, hx, ha, e, hxm, ham, rfl⟩ |
    ⟨U, inst, hU, hr⟩
  · obtain ⟨v, hv, e, hc⟩ := Progression.fill hd (graded_le hz.1) (N_eq hz.1) hz.2 hm ht
    exact ⟨v, hv, e, le_max_of_le_left hc⟩
  · obtain ⟨v, hv, eb, hc⟩ := hk A G f x a hx ha e hxm ham
    exact ⟨v, hv, eb, le_max_of_le_right (le_max_of_le_left hc)⟩
  · obtain ⟨v, hv, e, hc⟩ := Cone.fill_of_ratios U (by omega) (graded_le hz.1)
      (N_eq hz.1) hz.2 hr
    exact ⟨v, hv, e, le_max_of_le_right (le_max_of_le_right
      (hc.trans (Nat.mul_le_mul hm hU)))⟩

theorem restricted_log (u : d ≤ wedgeRank d) (w m L : ℕ) (hd : 2 ≤ d) :
    ∃ Q₀ : ℕ, ∀ (F : Type) [Field F] [Finite F], Q₀ ≤ Nat.card F →
      ∀ (z : Chain (SquareGL F d)) a b, Test u w z a b →
        z.support.card + a.support.card + b.support.card ≤ m →
        Restricted d m L z → Within d z := by
  obtain ⟨B, hB⟩ := restricted_bound d m L hd
  obtain ⟨Q, hQ⟩ := Threshold.eventual d B (by omega)
  refine ⟨Q, fun F _ _ hsize z a b hw hs hr => ?_⟩
  obtain ⟨v, hv, e, hc⟩ := extend_fill
    (hB _ z ⟨hw.1, hw.2.2.2.1⟩ (by omega) hr)
  exact ⟨v, hv, e, (Nat.cast_le.mpr hc).trans (hQ _ hsize)⟩

#print axioms rank_le
#print axioms qualitative_iff
#print axioms extend_fill
#print axioms eventual_of_uniform
#print axioms restricted_bound
#print axioms restricted_log

end WeightProof.Growth

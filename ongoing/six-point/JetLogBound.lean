import JetContraction

/-!
A generic Frobenius relation gives logarithmic fillings on the entire tower at every good closed point, with the original matrix size.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.AbelianGrowth WeightProof.PatternTransfer
open Filter SixPoint.Elimination
open scoped Classical

namespace WeightProof.Jets

local notation "UF" => Filter.hyperfilter ℕ
local notation "𝓤" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {d n m : ℕ}


variable {S : Type} [CommRing S] [IsDomain S] [Algebra.FiniteType ℤ S]

omit [IsDomain S] [Algebra.FiniteType ℤ S] in
theorem level_finite (hd : 0 < d) {z : Chain (SquareGL S n)} (hz : z ∈ Cycle _ d)
    (I : Ideal S) (t : ℕ) [Finite (levels I t)] : ∃ m, At I z d m t := by
  let _ := Fintype.ofFinite (SquareGL (levels I t) n)
  obtain ⟨v,hv,he⟩ := finite_boundary hd (push_cycle (SquareGL.map (test I t) n) hz)
  exact ⟨v.support.card,v,hv,he,le_rfl⟩

theorem log_bound (hd : 0 < d) {z : Chain (SquareGL S n)} (hz : z ∈ Cycle _ d)
    (p : ℕ) [ExpChar S p] (e : ℕ) {q : ℚ} (hq : q ≠ 0)
    (hu : push (SquareGL.map (algebraMap S (FractionRing S)) n)
      (push (SquareGL.map (iterateFrobenius S p e) n) z - q • z) ∈ Boundary _ d) :
    ∃ b : S, b ≠ 0 ∧ ∃ c : ℕ, ∀ I : Ideal S, I.IsMaximal → b ∉ I →
      ∃ m : ℕ, ∀ k t : ℕ, t ≤ p ^ (e*k) → At I z d (m+k*c) t := by
  obtain ⟨v,hv,he⟩ := hu
  obtain ⟨b,hb,ho⟩ := spread (m := v.support.card) (d := d) (L := FractionRing S)
    _ ⟨v,hv,he,le_rfl⟩
  refine ⟨b,hb,v.support.card,fun I hi hbi => ?_⟩
  let _ := Algebra.FiniteType.isNoetherianRing ℤ S
  let _ := Ideal.Quotient.field I
  have : Finite (S ⧸ I) := @finite_field (S ⧸ I) _ (Algebra.FiniteType.quotient ℤ I)
  have : Finite (levels I 1) := finite_power I 1
  obtain ⟨m,hm⟩ := level_finite hd hz I 1
  exact ⟨m,fun k _ ht => frobenius_tower p e hq hm
    (fun t => ho _ (test I t) (test_unit hi hbi t)) k ht⟩

#print axioms level_finite
#print axioms log_bound

end WeightProof.Jets

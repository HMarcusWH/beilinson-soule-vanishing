import JetDenominator

/-!
A chosen generic witness specializes on every ring over one principal open. Both the matrix rank and filling budget are unchanged.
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

open Bounded

variable {S : Type} [CommRing S] [IsDomain S]

variable {L : Type} [Field L] [Algebra S L] [IsFractionRing S L]

def Works (z : Chain (SquareGL S n)) (d m : ℕ) (b : S) : Prop :=
  ∀ (R : Type) [CommRing R] (f : S →+* R), IsUnit (f b) →
    Filled d m (push (SquareGL.map f n) z)

theorem spread (z : Chain (SquareGL S n))
    (h : Filled d m (push (SquareGL.map (algebraMap S L) n) z)) :
    ∃ b : S, b ≠ 0 ∧ Works z d m b := by
  obtain ⟨v,hv,he,hc⟩ := h
  let T := matrixNames (labels v)
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors S) T
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp b.prop
  obtain ⟨B,a,ha,ht,hu⟩ := chart_at T b.val hn hb (Localization.Away b.val)
  let f := SquareGL.map B.subtype n
  let g := retr B n
  have hr : Function.LeftInverse g f := section_retr _ _
  have g1 : g 1 = 1 := by rw [← map_one f]; exact hr 1
  have fixed : push f (send g v) = v := by
    change send f (send g v) = v
    rw [send_send]
    exact send_fixed _ v (entries_lift B (labels v) ht)
  have hy : Filled d m (push (SquareGL.map a n) z) := by
    refine ⟨send g v,send_graded g g1 hv,?_,(Finset.card_le_card
      (Finsupp.mapDomain_support (f := Slat.map g))).trans (Finset.card_image_le.trans hc)⟩
    apply push_inj f g hr
    rw [← bd_push, fixed, he]
    exact (by rw [push_comp,ha])
  refine ⟨b,hn,?_⟩
  intro R _ p hp
  obtain ⟨j,hj⟩ := hu R p hp
  rw [← hj,← push_comp]
  exact reduce_cost _ hy

#print axioms spread

end WeightProof.Jets

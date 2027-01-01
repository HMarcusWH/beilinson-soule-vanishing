import Equivalence
import KernelPrism
import WedgeKernel
import Scalar
import Four
import Coset

/-!
Unconditional ranges of the fixed-rank growth test.
Here the Lean variable w is the Adams weight minus one, including w = 3
in degree eight. No homology-stability hypothesis enters these estimates.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open PolyRep SixPoint SixPoint.Elimination

namespace WeightProof.Range

open Growth

variable {F : Type} [Field F] {w m d : ℕ} {u : d ≤ wedgeRank d}
    {z : Chain (SquareGL F d)} {a : Chain (SquareGL F d × SquareGL F d)}
    {b : Chain (SquareGL F (wedgeRank d))}

/-- For fixed total integral mass, all sufficiently high weights
have identically zero input cycle, even before extending scalars. -/
theorem high_weight (hd : d = 2*(w+1)) (hw : 2*m+4 ≤ w)
    (h : Test u w z a b) (hm : InputMass m z a b) : z = 0 := by
  subst d
  exact Four.mass_zero (Scalar.pad_injective F u) (Scalar.gap w m hw) h hm

/-- At every rank the zero chain image under the exterior map suffices.
Only the cycle is needed here. -/
theorem exterior_zero (hd : 3 ≤ d) (hz : z ∈ Cycle (SquareGL F d) d)
    (he : push ((wedge d).gl F) z = 0) :
    Filled d (z.support.card * KernelPrism.price 2 d) z := by
  obtain ⟨inst, hc⟩ := WedgeKernel.small F d hd
  exact KernelPrism.fill _ 2 hc hz he

/-- At the exceptional weight four the input witness itself gives a short
filling when its vertices lie in the image subgroup. -/
theorem image_witness (hd : d = 8) (h : Test u 3 z a b)
    (hi : ∀ g ∈ labels b, g ∈ ((wedge d).gl F).range) :
    Filled d ((z.support.card + b.support.card * (d+2)) * KernelPrism.price 2 d +
      b.support.card) z := by
  obtain ⟨hz, _, hb, ec, _, eb⟩ := h
  have hc : (d : ℤ) - 2^3 = 0 := by rw [hd]; decide
  rw [hc, Int.cast_zero, zero_smul, sub_zero] at eb
  obtain ⟨inst, hk⟩ := WedgeKernel.small F d (by omega)
  exact KernelPrism.lift_fill _ 2 hk ⟨hz, ec⟩ hb eb hi

/-- If the exterior witness has zero boundary, the same bound works
at every weight. This includes arbitrary support in the exceptional degree. -/
theorem closed_exterior (hd : d = 2*(w+1)) (hw : 0 < w)
    (h : Test u w z a b) (hb : bd b = 0) :
    Filled d (z.support.card * KernelPrism.price 2 d) z := by
  subst d
  obtain ⟨hz, _, _, ec, _, eb⟩ := h
  rcases Scalar.dichotomy w hw with hc | hc
  · rw [hc, Int.cast_zero, zero_smul, sub_zero] at eb
    exact exterior_zero (by omega) ⟨hz, ec⟩ (eb.symm.trans hb)
  · have e := Four.closed_zero (Scalar.pad_injective F u) hc eb hb
    exact ⟨0, zero_mem _, (map_zero _).trans e.symm, by simp⟩

/-- Four terms total, with unrestricted rational coefficients. The bound
is zero except at degree eight. The latter uses at most two input terms
in z and the two-element kernel prism. -/
theorem four (hd : d = 2*(w+1)) (hw : 0 < w) (h : Test u w z a b)
    (hs : z.support.card + a.support.card + b.support.card ≤ 4) :
    Filled d (if d = 8 then 2044 else 0) z := by
  have he : Even d := ⟨w+1, by omega⟩
  have hp : 2 ≤ d := by omega
  by_cases hn : z = 0
  · exact ⟨0, zero_mem _, (map_zero _).trans hn.symm, by simp⟩
  have low := SmallBudget.support_pair hp he h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.1 hn
  have hb : b = 0 := Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp (by omega))
  obtain ⟨v, hv, e, hc⟩ := closed_exterior hd hw h (by rw [hb, map_zero])
  have h8 : d = 8 := by
    rcases Scalar.dichotomy w hw with hw' | hw'
    · have := (Scalar.zero_iff w).mp hw'
      omega
    · subst d
      exact (hn (Four.zero hp he (Scalar.pad_injective F u) hw' h hs)).elim
  have hz : z.support.card ≤ 2 := by omega
  refine ⟨v, hv, e, hc.trans ((Nat.mul_le_mul_right _ hz).trans ?_)⟩
  rw [h8]
  decide

/-- The exact eventual logarithmic inequality, simultaneously at all
positive tested weights, for every total support budget at most four. -/
theorem log_four (w : ℕ) (hw : 0 < w) (m : ℕ) (hm : m ≤ 4) :
    Logarithmic (d := 2*(w+1)) (rank_le (by omega)) w m := by
  obtain ⟨Q, hQ⟩ := Threshold.eventual (2*(w+1)) (if 2*(w+1) = 8 then 2044 else 0)
    (by omega)
  refine ⟨Q, fun F _ _ hsize z a b h hs => ?_⟩
  obtain ⟨v, hv, e, hc⟩ := extend_fill (four rfl hw h (hs.trans hm))
  exact ⟨v, hv, e, (Nat.cast_le.mpr hc).trans (hQ _ hsize)⟩

#print axioms high_weight
#print axioms exterior_zero
#print axioms image_witness
#print axioms closed_exterior
#print axioms four
#print axioms log_four

end WeightProof.Range

import Simultaneous
import Sharp
import TwoCycle

/-!
A rational support cutoff from the diagonal equation. The price below
depends only on degree and support. All the fillings in the short range
are already over the original field.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.Elimination

namespace WeightProof.WitnessRange

open Growth Simultaneous

variable {F : Type} [Field F] {w m d : ℕ} {u : d ≤ wedgeRank d}
    {z : Chain (SquareGL F d)} {a : Chain (SquareGL F d × SquareGL F d)}
    {b : Chain (SquareGL F (wedgeRank d))}

def price (d m : ℕ) :=
  max (TwoCycle.bound d) (max (m * KernelPrism.price 2 d) (m + (m + m * (d+2)) * Degenerate.price d))

/-- The diagonal projection and cone arguments isolate the following
necessary conditions for failure of the explicit bound. -/
theorem obstruction (hd : d = 2*(w+1)) (hw : 0 < w)
    (ht : Test u w z a b) (hs : z.support.card + a.support.card + b.support.card ≤ m)
    (h : ¬ Filled d (price d m) z) :
    3 ≤ z.support.card ∧ bd b ≠ 0 ∧ ¬ Diagonal.Gap d a ∧
    (∃ t ∈ z.support, d < (entries t).card) ∧
    3*(w+2) ≤ a.support.card ∧ 3*(w+1)+7 ≤ m := by
  have hc : z ∈ Cycle _ d := ⟨ht.1, ht.2.2.2.1⟩
  have hz : z.support.card ≤ m := by omega
  have hm : z.support.card ≤ m + m * (d+2) := hz.trans (Nat.le_add_right ..)
  have hn : 3 ≤ z.support.card := by
    by_contra! hsmall
    obtain ⟨v, hv, e, hk⟩ := TwoCycle.fill (by omega) ⟨w+1, by omega⟩ hc (by omega)
    exact h ⟨v, hv, e, hk.trans (le_max_left ..)⟩
  have hb : bd b ≠ 0 := by
    intro he
    obtain ⟨v, hv, e, hk⟩ := Range.closed_exterior hd hw ht he
    exact h ⟨v, hv, e, hk.trans (le_max_of_le_right
      (le_max_of_le_left (Nat.mul_le_mul_right _ hz)))⟩
  have ng : ¬ Diagonal.Gap d a := by
    intro hg
    obtain ⟨v, hv, e, hk⟩ := Diagonal.fill_of_gap hc ht.2.1 ht.2.2.2.2.1 hg
    exact h ⟨v, hv, e, hk.trans (le_max_of_le_right (le_max_of_le_right
      (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hm))))⟩
  have ex : ∃ t ∈ z.support, d < (entries t).card := by
    by_contra! he
    obtain ⟨v, hv, e, hk⟩ := Degenerate.fill hc he
    exact h ⟨v, hv, e, hk.trans (le_max_of_le_right (le_max_of_le_right
      ((Nat.mul_le_mul_right _ hm).trans (Nat.le_add_left ..))))⟩
  have ha : 3*(w+2) ≤ a.support.card := by
    subst d
    by_contra! hlt
    obtain ⟨v, hv, e, hk⟩ := Sharp.fill (by omega) hc ht.2.1 ht.2.2.2.2.1 hlt
    have ha' : a.support.card ≤ m := by omega
    exact h ⟨v, hv, e, hk.trans (le_max_of_le_right (le_max_of_le_right
      (Nat.add_le_add ha' (Nat.mul_le_mul_right _
        (Nat.add_le_add hz (Nat.mul_le_mul_right _ ha'))))))⟩
  have nb : b ≠ 0 := fun e => hb (by rw [e, map_zero])
  have := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr nb)
  exact ⟨hn, hb, ng, ex, ha, by omega⟩

/-- At each weight the total rational support can grow linearly
with the weight. No integrality or coefficient bound is needed. -/
theorem short (hd : d = 2*(w+1)) (hw : 0 < w)
    (ht : Test u w z a b) (hs : z.support.card + a.support.card + b.support.card ≤ m)
    (hm : m ≤ 3*(w+1)+6) : Filled d (price d m) z := by
  by_contra h
  have := (obstruction hd hw ht hs h).2.2.2.2.2
  omega

theorem logarithmic (w : ℕ) (hw : 0 < w) (m : ℕ) (hm : m ≤ 3*(w+1)+6) :
    Logarithmic (pad w hw) w m := by
  obtain ⟨Q, hQ⟩ := Threshold.eventual (degree w) (price (degree w) m)
    (by unfold degree; omega)
  refine ⟨Q, fun F _ _ hsize z a b ht hs => ?_⟩
  obtain ⟨v, hv, e, hc⟩ := extend_fill (short rfl hw ht hs hm)
  exact ⟨v, hv, e, (Nat.cast_le.mpr hc).trans (hQ _ hsize)⟩

theorem log_twelve (w : ℕ) (hw : 0 < w) (m : ℕ) (hm : m ≤ 12) :
    Logarithmic (pad w hw) w m :=
  logarithmic w hw m (by omega)

#print axioms obstruction
#print axioms short
#print axioms logarithmic
#print axioms log_twelve

end WeightProof.WitnessRange

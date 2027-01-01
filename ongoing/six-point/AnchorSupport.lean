import AnchorBudget
import Survivors

/-!
Quantitative consequences for the fixed-rank support problem. These
are over the input field, before any scalar extension or stabilization.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget PolyRep SixPoint.Elimination
open WeightProof
open scoped Classical

namespace WeightProof.Anchor

open WeightProof.Growth WeightProof.Simultaneous

variable {F : Type} [Field F] {w m d : ℕ} {u : d ≤ wedgeRank d}
    {z : Chain (SquareGL F d)} {a : Chain (SquareGL F d × SquareGL F d)}
    {b : Chain (SquareGL F (wedgeRank d))}

theorem supported_test (hd : 4 ≤ d) (ht : Test u w z a b)
    {A Z : ℕ} (ha : a.support.card ≤ A) (hz : z.support.card ≤ Z) (h : A < minimum d) :
    Filled d (budget d A Z) z := by
  obtain ⟨v,hv,ev,cv⟩ := small_diagonal (z := z) hd ⟨ht.1,ht.2.2.2.1⟩ ht.2.1 ht.2.2.2.2.1
    (ha.trans_lt h)
  exact ⟨v,hv,ev,cv.trans (budget_mono ha hz)⟩

/-- This covers in particular the support profile (4,16,2). There is
no hypothesis on the number of terms in the exterior witness. -/
theorem four_sixteen {j : 4 ≤ wedgeRank 4} {x : Chain (SquareGL F 4)}
    {y : Chain (SquareGL F 4 × SquareGL F 4)} {v : Chain (SquareGL F (wedgeRank 4))}
    (h : Test j 1 x y v) (hx : x.support.card ≤ 4) (hy : y.support.card ≤ 16) :
    Filled 4 (budget 4 16 4) x :=
  supported_test (by decide) h hy hx (by decide)

def lowerBudget (w : ℕ) :=
  minimum (degree w) + max 4 (w+2) + if w = 3 then 1 else 2

def totalCost (d m : ℕ) := max (Survivors.price d m) (budget d m m)

theorem low_support (hw : 0 < w) (hd : d = degree w) (ht : Test u w z a b)
    (hs : z.support.card + a.support.card + b.support.card ≤ m)
    (hm : m < lowerBudget w) : Filled d (totalCost d m) z := by
  by_cases hf : Filled d (Survivors.price d m) z
  · obtain ⟨v,hv,e,hk⟩ := hf
    exact ⟨v,hv,e,hk.trans (le_max_left ..)⟩
  have surv := Survivors.screen hd hw ht hs hf
  obtain ⟨hz,_,_,_,_,_,_,_,_,_,hz',_,h1,_,_,hb,_⟩ := surv
  have hh := hz'.trans (Finset.card_filter_le ..)
  have nb : b ≠ 0 := fun e => hb (by rw [e,map_zero])
  have := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr nb)
  have ha : a.support.card < minimum d := by
    unfold lowerBudget at hm
    rw [← hd] at hm
    split at hm
    · omega
    · rename_i h
      have := (h1 h).1
      omega
  have hd' : 4 ≤ d := by unfold degree at hd; omega
  obtain ⟨v,hv,e,cv⟩ := supported_test hd' ht le_rfl le_rfl ha
  have hcm : budget d a.support.card z.support.card ≤ budget d m m :=
    budget_mono (by omega) (by omega)
  exact ⟨v,hv,e,le_max_of_le_right (cv.trans hcm)⟩

theorem lower_thirty (hw : 0 < w) : 30 ≤ lowerBudget w := by
  rw [lowerBudget,degree,even_minimum]
  split <;> omega

theorem twenty_nine (hw : 0 < w) (hd : d = degree w) (ht : Test u w z a b)
    (hs : z.support.card + a.support.card + b.support.card ≤ 29) : Filled d (totalCost d 29) z :=
  low_support hw hd ht hs (lower_thirty hw)

theorem log_below (w : ℕ) (hw : 0 < w) (m : ℕ) (hm : m < lowerBudget w) :
    Logarithmic (pad w hw) w m := by
  obtain ⟨Q,hQ⟩ := Threshold.eventual (degree w) (totalCost (degree w) m) (by unfold degree; omega)
  refine ⟨Q,fun F _ _ hsize z a b ht hs => ?_⟩
  obtain ⟨v,hv,e,hc⟩ := extend_fill (low_support hw rfl ht hs hm)
  exact ⟨v,hv,e,(Nat.cast_le.mpr hc).trans (hQ _ hsize)⟩

theorem log_twenty_nine (w : ℕ) (hw : 0 < w) (m : ℕ) (hm : m ≤ 29) :
    Logarithmic (pad w hw) w m :=
  log_below w hw m (lt_of_le_of_lt hm (lower_thirty hw))

#print axioms supported_test
#print axioms four_sixteen
#print axioms low_support
#print axioms lower_thirty
#print axioms twenty_nine
#print axioms log_below
#print axioms log_twenty_nine

end WeightProof.Anchor

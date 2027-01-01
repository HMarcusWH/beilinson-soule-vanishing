import Range

/-!
For integral data, one bound at each budget can be required uniformly
over the weights as well as over finite fields. Reduce the remaining
test to a finite range of weights per budget. No such restriction on
rational inputs is used without changing the budget.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Elimination

namespace WeightProof.Simultaneous

open Growth WeightProof.Equivalence

abbrev degree (w : ℕ) := 2*(w+1)

theorem pad (w : ℕ) (hw : 0 < w) : degree w ≤ wedgeRank (degree w) :=
  rank_le (by unfold degree; omega)

def AtMass (w : ℕ) (hw : 0 < w) (m B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (z : Chain (SquareGL F (degree w))) a b,
    Test (pad w hw) w z a b → InputMass m z a b →
      FilledMass (degree w) B (push (inc F (degree w)) z)

def SharedMass : Prop :=
  ∀ m : ℕ, ∃ B : ℕ, ∀ (w : ℕ) (hw : 0 < w), AtMass w hw m B

def AllSupport : Prop :=
  ∀ (w : ℕ) (hw : 0 < w), Uniform (pad w hw) w

/-- Only integral inputs in this range need to be tested. The conclusion
here just requires rational support, even though the input uses mass. -/
def Remaining : Prop :=
  ∀ (m w : ℕ) (hw : 0 < w), w < 2*m+4 →
    ∃ B : ℕ, ∀ (F : Type) [Field F] [Finite F] (z : Chain (SquareGL F (degree w))) a b,
      Test (pad w hw) w z a b → InputMass m z a b →
        5 ≤ z.support.card + a.support.card + b.support.card →
        bd b ≠ 0 → ¬ Restricted (degree w) m m z →
        Filled (degree w) B (push (inc F (degree w)) z)

private theorem mono {w m B C : ℕ} {hw : 0 < w} (h : AtMass w hw m B) (e : B ≤ C) :
    AtMass w hw m C := by
  intro F inst fin z a b ht hm
  obtain ⟨v, D, hd, hv, he, x, hx, ex⟩ := h F z a b ht hm
  exact ⟨v, D, hd, hv, he, x, hx.trans e, ex⟩

/-- The order of the weight and budget quantifiers can be exchanged
after conversion to integral mass. -/
theorem shared_iff_support : SharedMass ↔ AllSupport := by
  constructor
  · intro h w hw
    apply (uniform_iff_mass _ _).mpr
    intro m
    obtain ⟨B, hB⟩ := h m
    exact ⟨B, hB w hw⟩
  · intro h m
    have low (n : ℕ) : ∃ B : ℕ, ∀ (w : ℕ) (hw : 0 < w), w < n → AtMass w hw m B := by
      induction n with
      | zero => exact ⟨0, fun w _ he => (Nat.not_lt_zero w he).elim⟩
      | succ n ih =>
        obtain ⟨B, hB⟩ := ih
        by_cases hn : 0 < n
        · obtain ⟨C, hC⟩ := (uniform_iff_mass _ _).mp (h n hn) m
          refine ⟨max B C, fun w hw he => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with hlt | rfl
          · exact mono (hB w hw hlt) (le_max_left ..)
          · exact mono hC (le_max_right ..)
        · exact ⟨0, fun w hw he => by omega⟩
    obtain ⟨B, hB⟩ := low (2*m+4)
    refine ⟨B, fun w hw => ?_⟩
    by_cases hlt : w < 2*m+4
    · exact hB w hw hlt
    intro F inst fin z a b ht hm
    rw [Range.high_weight rfl (le_of_not_gt hlt) ht hm, map_zero]
    exact ⟨0, 1, Nat.one_pos, zero_mem _, by simp, 0, by simp [mass], map_zero _⟩

private theorem larger {G : Type} [Group G] {d B C : ℕ} {z : Chain G}
    (h : Filled d B z) (e : B ≤ C) : Filled d C z := by
  obtain ⟨v, hv, he, hs⟩ := h
  exact ⟨v, hv, he, hs.trans e⟩

theorem shared_iff_remaining : SharedMass ↔ Remaining := by
  constructor
  · intro h m w hw _
    obtain ⟨B, hB⟩ := h m
    exact ⟨B, fun F _ _ z a b ht hm _ _ _ => filled_of_mass (hB w hw F z a b ht hm)⟩
  · intro h
    apply shared_iff_support.mpr
    intro w hw
    apply (uniform_iff_mass _ _).mpr
    intro m
    by_cases high : 2*m+4 ≤ w
    · refine ⟨0, fun F _ _ z a b ht hm => ?_⟩
      rw [Range.high_weight rfl high ht hm, map_zero]
      exact ⟨0, 1, Nat.one_pos, zero_mem _, by simp, 0, by simp [mass], map_zero _⟩
    obtain ⟨B, hB⟩ := h m w hw (lt_of_not_ge high)
    obtain ⟨C, hC⟩ := restricted_bound (degree w) m m (by unfold degree; omega)
    let k := max (max B C) (max 2044 (m * KernelPrism.price 2 (degree w)))
    refine ⟨budget (k+1) (max m (degree w + 2)), fun F _ _ z a b ht hm => ?_⟩
    obtain ⟨i, j, l, hij, hz, ha, hb⟩ := hm
    have hs : z.support.card ≤ m := (mass_card hz).trans (by omega)
    have hzm : Mass m z := by
      obtain ⟨v, hv, he⟩ := hz
      exact ⟨v, hv.trans (by omega), he⟩
    apply mass_of_filled (mass_push hzm _)
    by_cases h4 : z.support.card + a.support.card + b.support.card ≤ 4
    · exact larger (extend_fill (Range.four rfl hw ht h4))
        (le_max_of_le_right (le_max_of_le_left (by split <;> omega)))
    by_cases h0 : bd b = 0
    · exact larger (extend_fill (Range.closed_exterior rfl hw ht h0))
        (le_max_of_le_right (le_max_of_le_right (Nat.mul_le_mul_right _ hs)))
    by_cases hr : Restricted (degree w) m m z
    · exact larger (extend_fill (hC _ _ ⟨ht.1, ht.2.2.2.1⟩ hs hr))
        (le_max_of_le_left (le_max_right ..))
    exact larger (hB F z a b ht ⟨i, j, l, hij, hz, ha, hb⟩ (by omega) h0 hr)
      (le_max_of_le_left (le_max_left ..))

theorem shared_iff_closed :
    SharedMass ↔ ∀ (w : ℕ) (hw : 0 < w) (F : Type) [Field F] [IsAlgClosed F],
      Qualitative (pad w hw) w F := by
  rw [shared_iff_support]
  exact ⟨fun h w hw => (uniform_iff_closed _ _).mp (h w hw),
    fun h w hw => (uniform_iff_closed _ _).mpr (h w hw)⟩

/-- The remaining assertion is the sole hypothesis here. -/
theorem logarithmic_of_remaining (h : Remaining) : AllWeights := by
  intro w hw m
  exact eventual_of_uniform (by unfold degree; omega)
    (shared_iff_support.mp (shared_iff_remaining.mpr h) w hw) m

#print axioms pad
#print axioms shared_iff_support
#print axioms shared_iff_remaining
#print axioms shared_iff_closed
#print axioms logarithmic_of_remaining

end WeightProof.Simultaneous

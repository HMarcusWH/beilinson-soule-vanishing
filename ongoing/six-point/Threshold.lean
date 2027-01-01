import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
The rational support threshold in Stable.md, §2. Costs need only be
attainable, so no maximum over a family of inputs or minimum over a family
of outputs needs to be constructed first.
-/

set_option autoImplicit false

namespace WeightProof.Threshold

/-- A sufficient inequality that also works for a variable budget. -/
theorem of_sq {d B Q : ℝ} (hd : 0 < d) (hQ : 1 < Real.log Q)
    (h : (B * d)^2 ≤ Real.log Q) :
    B ≤ Real.log Q / (d * Real.log (Real.log Q)) := by
  have hx : 0 < Real.log Q := zero_lt_one.trans hQ
  have hlog : Real.log (Real.log Q) ≤ Real.sqrt (Real.log Q) := by
    have e := Real.two_mul_le_exp (x := Real.log (Real.sqrt (Real.log Q)))
    rw [Real.exp_log (Real.sqrt_pos.mpr hx), Real.log_sqrt hx.le,
      mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at e
    exact e
  apply (le_div_iff₀ (mul_pos hd (Real.log_pos hQ))).mpr
  rw [← mul_assoc]
  exact (mul_le_mul (Real.le_sqrt_of_sq_le h) hlog (Real.log_pos hQ).le
    (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt hx.le).le

/-- A fixed support bound implies the stated logarithmic bound for every
natural field size above a single cutoff. -/
theorem eventual (d B : ℕ) (hd : 0 < d) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      (B : ℝ) ≤ Real.log (Q : ℝ) / ((d : ℝ) * Real.log (Real.log (Q : ℝ))) := by
  obtain ⟨Q₀, h₀⟩ := exists_nat_gt (Real.exp (max 1 (((B : ℝ) * d)^2)))
  refine ⟨Q₀, fun Q hQ => ?_⟩
  have h := Real.log_lt_log (Real.exp_pos _) (h₀.trans_le (Nat.cast_le.mpr hQ))
  rw [Real.log_exp, max_lt_iff] at h
  exact of_sq (Nat.cast_pos.mpr hd) h.1 h.2.le

/-- `C i k` says that cost `k` is attainable at input `i`. A failure of the
eventual estimate supplies arbitrarily large field sizes at which *every*
attainable cost exceeds both the threshold and any prescribed constant. -/
theorem obstruction {I : Type*} (d : ℕ) (hd : 0 < d) (Q : I → ℕ) (C : I → ℕ → Prop)
    (h : ¬ ∃ Q₀ : ℕ, ∀ i, Q₀ ≤ Q i → ∃ k, C i k ∧
      (k : ℝ) ≤ Real.log (Q i : ℝ) / ((d : ℝ) * Real.log (Real.log (Q i : ℝ)))) :
    ∀ B L : ℕ, ∃ i, L ≤ Q i ∧ ∀ k, C i k → B < k ∧
      Real.log (Q i : ℝ) / ((d : ℝ) * Real.log (Real.log (Q i : ℝ))) < (k : ℝ) := by
  intro B L
  obtain ⟨Q₀, h₀⟩ := eventual d B hd
  have bad := not_forall.mp (not_exists.mp h (max Q₀ L))
  obtain ⟨i, hi⟩ := bad
  obtain ⟨hQ, hn⟩ := not_imp.mp hi
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hQ
  refine ⟨i, h₂, fun k hk => ?_⟩
  have ht := lt_of_not_ge (fun he => hn ⟨k, hk, he⟩)
  exact ⟨Nat.cast_lt.mp ((h₀ _ h₁).trans_lt ht), ht⟩

#print axioms of_sq
#print axioms eventual
#print axioms obstruction

end WeightProof.Threshold

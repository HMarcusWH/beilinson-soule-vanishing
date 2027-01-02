import WordReach

/-!
For rank r the two-step criterion needs only returns of length less than r.
This bound applies to each deletion separately in every characteristic.
-/

noncomputable section
set_option autoImplicit false

open scoped Classical
open Module

namespace WeightProof.Recognizable

variable {k I J V W : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

variable {A B : I → V ≃ₗ[k] V} {i : I} {m n : ℕ}

def stage (A B : I → V ≃ₗ[k] V) (i : I) (m : ℕ) : Submodule k V :=
  Submodule.span k {y | ∃ j, j ≠ i ∧ ∃ (x : V) (w : Path I),
    avoid i w ∧ w.length < m ∧ travel A w (defect A B j x) = y}

theorem stage_mono (e : m ≤ n) : stage A B i m ≤ stage A B i n := by
  apply Submodule.span_mono
  rintro _ ⟨j,hj,x,w,hw,hm,rfl⟩
  exact ⟨j,hj,x,w,hw,hm.trans_le e,rfl⟩

theorem stage_step {b : Letter I} (hb : b.1 ≠ i ∧ b.2 ≠ i)
    {x : V} (hx : x ∈ stage A B i m) :
    step A b x ∈ stage A B i (m+1) := by
  suffices hh : stage A B i m ≤ (stage A B i (m+1)).comap (step A b).toLinearMap from hh hx
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,y,w,hw,hm,rfl⟩
  exact Submodule.subset_span ⟨j,hj,y,b::w,(avoid_cons ..).mpr ⟨hb,hw⟩,
    Nat.succ_lt_succ hm,rfl⟩

theorem stage_stop (h : stage A B i (m+1) ≤ stage A B i m) :
    reach A B i ≤ stage A B i m := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,x,w,hw,rfl⟩
  induction w with
  | nil => exact h (Submodule.subset_span ⟨j,hj,x,[],hw,Nat.zero_lt_succ m,rfl⟩)
  | cons a w ih =>
    obtain ⟨ha,ht⟩ := (avoid_cons ..).mp hw
    exact h (stage_step ha (ih ht))

variable [FiniteDimensional k V]

theorem stage_growth (h : ¬ reach A B i ≤ stage A B i m) :
    m < finrank k (stage A B i (m+1)) := by
  have ht := fun {n : ℕ} (e : n ≤ m) =>
    Submodule.finrank_lt_finrank_of_lt (show stage A B i n < stage A B i (n+1) from
      ⟨stage_mono (by omega),fun g => h ((stage_stop g).trans (stage_mono e))⟩)
  induction m with
  | zero => exact lt_of_le_of_lt (Nat.zero_le _) (ht le_rfl)
  | succ m ih =>
    have h₀ : ¬ reach A B i ≤ stage A B i m :=
      fun g => h (g.trans (stage_mono (by omega)))
    exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih h₀ (fun e => ht (by omega)))) (ht le_rfl)

theorem stage_enough (A B : I → V ≃ₗ[k] V) (i : I) :
    reach A B i ≤ stage A B i (finrank k V) := by
  by_contra h
  exact (not_lt_of_ge (Submodule.finrank_le _)) (stage_growth h)

def ShortTest (A B : I → V ≃ₗ[k] V) : Prop :=
  ∀ i j a, j ≠ i → a ≠ i → ∀ x w, avoid i w → w.length < finrank k V →
    B a (travel A w (defect A B j x)) = A a (travel A w (defect A B j x))

theorem short_iff : ShortTest A B ↔ Test A B := by
  constructor
  · intro h i a ha x hx
    have hh : stage A B i (finrank k V) ≤
        LinearMap.ker ((B a).toLinearMap - (A a).toLinearMap) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,z,w,hw,hm,rfl⟩
      exact sub_eq_zero.mpr (h i j a hj ha z w hw hm)
    exact sub_eq_zero.mp (hh (stage_enough A B i hx))
  · intro h i j a hj ha x w hw _
    exact h _ _ ha _ (Submodule.subset_span ⟨j,hj,x,w,hw,rfl⟩)

theorem short_boundary {A B : Fin n → V ≃ₗ[k] V} (h : ShortTest A B) :
    ∃ U Z : Fin (n+1) → Cube (Fin n) V ≃ₗ[k] Cube (Fin n) V,
      deletionSum Z - deletionSum U = diagram B - diagram A :=
  ⟨_,_,diagram_boundary (test_layers (short_iff.mp h))⟩

#print axioms stage_mono
#print axioms stage_step
#print axioms stage_stop
#print axioms stage_growth
#print axioms stage_enough
#print axioms short_iff
#print axioms short_boundary

end WeightProof.Recognizable

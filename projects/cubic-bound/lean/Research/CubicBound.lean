module

public import Research.PoleUnits
public import Mathlib.Tactic.Module

/-!
The degree-three conclusion from the six verified routes.
The quotient map on the two paired generators and the comparison
formula are stated as hypotheses. All six valuations can be different.
-/

@[expose] public section

set_option autoImplicit false

namespace BeilinsonSoule.CubicBound

open BeilinsonSoule.FrameRoute BeilinsonSoule.OrderWitness BeilinsonSoule.CubicPaths
open BeilinsonSoule.PoleUnits

variable {k V : Type} [Field k] [AddCommGroup V]

def witness4 (v : Order k) (s t l z w : kˣ) (qs qt ql qz qw : ℤ) :=
  v.v s = qs ∧ v.v t = qt ∧ v.v l = ql ∧ v.v z = qz ∧ v.v w = qw

theorem cancel4 (F : Q kˣ → V) (laws : Law F)
    (s t l z w : kˣ) (v₁ v₂ v₃ : Order k)
    (w0 : witness4 v₁ s t l z w 1 (-2) 0 (-5) (-5))
    (w1 : witness4 v₂ s t l z w 1 1 0 1 0)
    (w2 : witness4 v₃ s t l z w (-1) (-1) (-1) (-4) (-4)) :
    -F (ab4Q s t l z w) + F (ac4Q s t l z w) - F (bc4Q s t l z w) = 0 := by
  obtain ⟨h0s,h0t,h0l,h0z,h0w⟩ := w0
  have z0 := ab4_zero F laws v₁ _ (ab4_cost _ s t l z w h0s h0t h0l h0z h0w)
    (ab4_product s t l z w)
  obtain ⟨h1s,h1t,h1l,h1z,h1w⟩ := w1
  have z1 := ac4_zero F laws v₂ _ (ac4_cost _ s t l z w h1s h1t h1l h1z h1w)
    (ac4_product s t l z w)
  obtain ⟨h2s,h2t,h2l,h2z,h2w⟩ := w2
  have z2 := bc4_zero F laws v₃ _ (bc4_cost _ s t l z w h2s h2t h2l h2z h2w)
    (bc4_product s t l z w)
  rw [z0,z1,z2,neg_zero,add_zero,sub_zero]

def witness23 (v : Order k) (s t l w : kˣ) (qs qt ql qw : ℤ) :=
  v.v s = qs ∧ v.v t = qt ∧ v.v l = ql ∧ v.v w = qw

theorem cancel23 (F : Q kˣ → V) (laws : Law F)
    (s t l w : kˣ) (v₁ v₂ v₃ : Order k)
    (w0 : witness23 v₁ s t l w (-1) 1 (-2) (-2))
    (w1 : witness23 v₂ s t l w 1 2 0 2)
    (w2 : witness23 v₃ s t l w (-2) (-1) (-4) (-6)) :
    -F (ab23Q s t l w) + F (ac23Q s t l w) - F (bc23Q s t l w) = 0 := by
  obtain ⟨h0s,h0t,h0l,h0w⟩ := w0
  have z0 := ab23_zero F laws v₁ _ (ab23_cost _ s t l w h0s h0t h0l h0w)
    (ab23_product s t l w)
  obtain ⟨h1s,h1t,h1l,h1w⟩ := w1
  have z1 := ac23_zero F laws v₂ _ (ac23_cost _ s t l w h1s h1t h1l h1w)
    (ac23_product s t l w)
  obtain ⟨h2s,h2t,h2l,h2w⟩ := w2
  have z2 := bc23_zero F laws v₃ _ (bc23_cost _ s t l w h2s h2t h2l h2w)
    (bc23_product s t l w)
  rw [z0,z1,z2,neg_zero,add_zero,sub_zero]

variable {H : Type} [AddCommGroup H] [Module ℚ H]

theorem through_kernel (B : Submodule ℚ H)
    (x y z : H) (hy : y ∈ B) (hz : z ∈ B)
    (comp : (4:ℚ) • x = y - (2:ℚ) • z) : x ∈ B := by
  have h := B.smul_mem (1/4:ℚ) (B.sub_mem hy (B.smul_mem (2:ℚ) hz))
  rw [← comp] at h
  convert h using 1
  module

theorem finite_sum {I : Type} [Fintype I] (B : Submodule ℚ H)
    (x : H) (w : I → ℚ) (y z : I → H)
    (hy : ∀ i, y i ∈ B) (hz : ∀ i, z i ∈ B)
    (comp : (4:ℚ) • x = (∑ i, w i • y i) - (2:ℚ) • ∑ i, w i • z i) :
    x ∈ B :=
  through_kernel B x _ _ (B.sum_mem fun i _ => B.smul_mem _ (hy i))
    (B.sum_mem fun i _ => B.smul_mem _ (hz i)) comp

end BeilinsonSoule.CubicBound

module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
A strict minimum test for a sum of six nonzero terms. The valuation
is written additively on the group of units. The final field element
can be zero. No choice of a value at zero is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace BeilinsonSoule.OrderWitness

variable {k : Type} [Field k]

def above (v : kˣ → ℤ) (a : kˣ) (z : k) : Prop :=
  ∀ w : kˣ, (w : k) = z → v a < v w

structure Order (k : Type) [Field k] where
  v : kˣ → ℤ
  mul : ∀ a b, v (a*b) = v a + v b
  triangle : ∀ (a : kˣ) (x y : k), above v a x → above v a y → above v a (x+y)

variable (d : Order k)

theorem one : d.v 1 = 0 := by
  have h := d.mul 1 1
  rw [one_mul] at h
  omega

theorem inv (z : kˣ) : d.v z⁻¹ = -(d.v z) := by
  have h := d.mul z z⁻¹
  rw [mul_inv_cancel,one] at h
  omega

theorem neg (z : kˣ) : d.v (-z) = d.v z := by
  have h := d.mul (-z) (-z)
  rw [neg_mul_neg,d.mul] at h
  omega

theorem above_unit (a w : kˣ) (h : d.v a < d.v w) : above d.v a (w:k) := by
  intro u e
  rw [show u=w from Units.ext e]
  exact h

theorem obstruction (w : kˣ) : ¬ above d.v w (w:k) := fun h => lt_irrefl _ (h w rfl)

theorem leading (a b c e f g : kˣ)
    (hb : d.v a < d.v b) (hc : d.v a < d.v c) (he : d.v a < d.v e)
    (hf : d.v a < d.v f) (hg : d.v a < d.v g) :
    (a:k)+b+c+e+f+g ≠ 0 := by
  intro h
  have H (w : kˣ) (u : d.v a < d.v w) : above d.v a (-(w:k)) := by
    have q := above_unit d a (-w) (by rwa [neg])
    simpa only [Units.val_neg] using q
  have e0 : above d.v a (- (b:k) + - (c:k) + - (e:k) + - (f:k) + - (g:k)) :=
    d.triangle a _ _ (d.triangle a _ _ (d.triangle a _ _ (d.triangle a _ _
      (H b hb) (H c hc)) (H e he)) (H f hf)) (H g hg)
  apply obstruction d a
  rwa [show - (b:k) + - (c:k) + - (e:k) + - (f:k) + - (g:k) = (a:k) by linear_combination -h] at e0

def clear (a b c d e f : ℤ) : Bool :=
  (decide (a<b) && decide (a<c) && decide (a<d) && decide (a<e) && decide (a<f)) ||
  (decide (b<a) && decide (b<c) && decide (b<d) && decide (b<e) && decide (b<f)) ||
  (decide (c<a) && decide (c<b) && decide (c<d) && decide (c<e) && decide (c<f)) ||
  (decide (d<a) && decide (d<b) && decide (d<c) && decide (d<e) && decide (d<f)) ||
  (decide (e<a) && decide (e<b) && decide (e<c) && decide (e<d) && decide (e<f)) ||
  (decide (f<a) && decide (f<b) && decide (f<c) && decide (f<d) && decide (f<e))

theorem nonzero (v : Order k) (a b c d e f : kˣ)
    (h : clear (v.v a) (v.v b) (v.v c) (v.v d) (v.v e) (v.v f) = true) :
    (a:k)+b+c+d+e+f ≠ 0 := by
  simp only [clear,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  intro H
  rcases h with (((((h|h)|h)|h)|h)|h)
  · obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
    apply leading v a b c d e f h1 h2 h3 h4 h5
    linear_combination H
  · obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
    apply leading v b a c d e f h1 h2 h3 h4 h5
    linear_combination H
  · obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
    apply leading v c a b d e f h1 h2 h3 h4 h5
    linear_combination H
  · obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
    apply leading v d a b c e f h1 h2 h3 h4 h5
    linear_combination H
  · obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
    apply leading v e a b c d f h1 h2 h3 h4 h5
    linear_combination H
  · obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
    apply leading v f a b c d e h1 h2 h3 h4 h5
    linear_combination H

end BeilinsonSoule.OrderWitness

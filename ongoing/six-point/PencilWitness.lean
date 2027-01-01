import Pencil

/-!
# Specializing the witnessed equations

A polynomial relation supplies a primitive cycle at each coefficient.
In descending order, the exterior row identifies the padded cycle modulo
boundaries with the exterior image of the next cycle. This step only uses
the indicated transport and reflection properties of two submodules.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Elimination

namespace SixPoint.PencilWitness

/-- An integral height bound independent of the scalar in the last row. -/
def cost (m d : ℕ) : ℕ :=
  let D := height d 1 + height d 0
  budget m (D+D)

variable {G H : Type} [Group G] [Group H] {m d : ℕ} {L J : G →* H}
  {c : ℤ} {z : Chain G} {a : Chain (G × G)} {b : Chain H}

private def slope (L J : G →* H) (t : Slots G H) : Triple G H →ₗ[ℚ] ℚ :=
  row L J 1 t - row L J 0 t

private theorem slope_cycle (t : Slat G) (x : Triple G H) :
    slope L J (.inl t) x = 0 := sub_self (bd x.1 t)

private theorem slope_diag (t : Slat (G × G)) (x : Triple G H) :
    slope L J (.inr (.inl t)) x = 0 :=
  sub_self ((push (diag G) x.1 - push (MonoidHom.inl G G) x.1 -
    push (MonoidHom.inr G G) x.1 - bd x.2.1) t)

private theorem last (t : Slat H) (x : Triple G H) :
    row L J c (.inr (.inr t)) x =
      push L x.1 t - (c : ℚ) * push J x.1 t - bd x.2.2 t := rfl

private theorem slope_last (t : Slat H) (x : Triple G H) :
    slope L J (.inr (.inr t)) x = -push J x.1 t := by
  rw [slope, LinearMap.sub_apply, last, last, Int.cast_zero, Int.cast_one, one_mul, zero_mul,
    sub_zero, sub_sub_sub_cancel_right, sub_sub_cancel_left]

private theorem affine (t : Slots G H) (x : Triple G H) :
    (row L J 0 t + (c : ℚ) • slope L J t) x = row L J c t x := by
  rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rcases t with t | t | t
  · rw [slope_cycle, mul_zero, add_zero]
    rfl
  · rw [slope_diag, mul_zero, add_zero]
    rfl
  · rw [last, last, slope_last, Int.cast_zero, zero_mul, sub_zero, mul_neg,
      ← sub_eq_add_neg, sub_right_comm]

private theorem primitive_of_rows {x u : Triple G H}
    (hx : x.1 ∈ Graded G d) (ha : x.2.1 ∈ Graded (G × G) (d+1))
    (h : ∀ t, row L J 0 t x + slope L J t u = 0) : x.1 ∈ Primitive G d := by
  refine ⟨⟨hx, Finsupp.ext fun t => ?_⟩, x.2.1, ha, ?_⟩
  · have e := h (.inl t)
    rw [slope_cycle, add_zero] at e
    exact e
  · symm
    apply sub_eq_zero.mp
    apply Finsupp.ext
    intro t
    have e := h (.inr (.inl t))
    rw [slope_diag, add_zero] at e
    exact e

private theorem transport_row {x y : Triple G H}
    (h : ∀ t, slope L J t x + row L J 0 t y = 0) :
    push J x.1 = push L y.1 - bd y.2.2 := by
  apply Finsupp.ext
  intro t
  have e := h (.inr (.inr t))
  rw [slope_last, last, Int.cast_zero, zero_mul, sub_zero] at e
  exact neg_add_eq_zero.mp e

/-- Above the coefficient bound, transport along `L` and reflection along
`J` on primitive cycles imply that the witnessed target lies in `R`.
Neither the rational input coefficients nor the orders of the groups
enter the bound. -/
theorem eliminate (R : Submodule ℚ (Chain G)) (S : Submodule ℚ (Chain H))
    (bound : Boundary H d ≤ S) (transport : ∀ x ∈ R, push L x ∈ S)
    (reflect : ∀ x ∈ Primitive G d, push J x ∈ S → x ∈ R)
    (h : Witness d L J c z a b)
    (hs : z.support.card + a.support.card + b.support.card ≤ m)
    (hc : cost m d < c.natAbs) : z ∈ R := by
  let Q := (Graded (G × G) (d+1)).prod (Graded H (d+1))
  let P := (Graded G d).prod Q
  let W := (Graded G d ⊓ R).prod Q
  have step (x y u : Triple G H) (hx : x ∈ P) (hy : y ∈ W)
      (e : ∀ t, slope L J t x + row L J 0 t y = 0)
      (g : ∀ t, row L J 0 t x + slope L J t u = 0) : x ∈ W := by
    refine ⟨⟨hx.1, reflect _ (primitive_of_rows hx.1 hx.2.1 g) ?_⟩, hx.2⟩
    rw [transport_row e]
    exact S.sub_mem (transport _ hy.1.2) (bound ⟨y.2.2, hy.2.2, rfl⟩)
  obtain ⟨T, v, f, ht, he, hv, ha, hb, hr⟩ := witness_columns h hs
  have hf (t) :
      (row L J 0 t + (c : ℚ) • slope L J t) (∑ i ∈ T, f i • v i) = 0 := by
    rw [he, affine, hr]
  have hw := Pencil.specialize (row L J 0) (slope L J) P W step
    m (height d 1 + height d 0) c hc T v ht hv ha hb f hf
  rw [he] at hw
  exact hw.1.2

#print axioms eliminate

end SixPoint.PencilWitness

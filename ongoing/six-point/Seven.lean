import HighSources
import EvenFaces

/-!
# An all-weight diagonal support bound

Each of the three colors requires q+1 sources to support the high
part of its projected residual cycle. In addition the two factor
directions force 2(2q−2) separate non-sources.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal WeightProof
open scoped Classical

namespace SixPoint.Seven

variable {G : Type} [Group G] {q : ℕ} {a : Chain (G × G)} {z : Chain G}

theorem width (G : Type) [Group G] (hq : 2 ≤ q) :
    HighSources.Width G (2*q) (q+1) := by
  intro x hx t ht hf
  have := EvenFaces.lower_bound (by omega) (even_two_mul q) hx ht hf
  omega

/-- All groups and even degrees 2q starting at four. Neither the size
of the cycle nor the coefficients enter the hypothesis. -/
theorem fill (hq : 2 ≤ q) (hz : z ∈ Cycle G (2*q)) (ha : a ∈ Graded (G × G) (2*q+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hc : a.support.card < 7*q-1) :
    ∃ v ∈ Graded G (2*q+1), bd v = z ∧ v.support.card ≤ a.support.card +
      (z.support.card + a.support.card * (2*q+2)) * Degenerate.price (2*q) :=
  HighSources.fill (by omega) (width G hq) hz ha ea (by omega)

#print axioms width
#print axioms fill

end SixPoint.Seven

import Compact
import Mathlib.RingTheory.Algebraic.Cardinality

/-!
A finite type specialization that keeps both the rank and the support
budget. In particular extending an algebraically closed field cannot
decrease the minimum rational filling support.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Elimination
open scoped Classical

namespace WeightProof.Specialize

open Bounded AbelianGrowth

variable {F E : Type} [Field F] [Field E] [IsAlgClosed F] {d r k : ℕ}

private theorem point (R : Type) [CommRing R] [Nontrivial R] [Algebra F R]
    [Algebra.FiniteType F R] : Nonempty (R →ₐ[F] F) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let _ := Ideal.Quotient.field m
  let _ := finite_of_finite_type_of_isJacobsonRing F (R ⧸ m)
  let _ := Algebra.IsAlgebraic.of_finite F (R ⧸ m)
  exact ⟨(IsAlgClosed.lift : (R ⧸ m) →ₐ[F] F).comp (Ideal.Quotient.mkₐ F m)⟩

/-- Specialize an actual filling. The finite type algebra contains
the entries of all output matrices and their inverses. -/
theorem reflect [Algebra F E] {z : Chain (SquareGL F r)}
    (h : Filled d k (push (SquareGL.map (algebraMap F E) r) z)) :
    Filled d k z := by
  obtain ⟨v, hv, e, hc⟩ := h
  let S := matrixNames (labels v)
  let R := Algebra.adjoin F (S : Set E)
  let _ : Algebra.FiniteType F R := Algebra.FiniteType.adjoin_of_finite S.finite_toSet
  let f := SquareGL.map R.toSubring.subtype r
  let g := retr R.toSubring r
  have hr : Function.LeftInverse g f := section_retr _ _
  have g1 : g 1 = 1 := by rw [← map_one f]; exact hr 1
  have fixed : push f (send g v) = v := by
    change send f (send g v) = v
    rw [send_send]
    exact send_fixed _ v (entries_lift R.toSubring (labels v)
      (fun _ hx => Algebra.subset_adjoin hx))
  have eq : bd (send g v) = push (SquareGL.map (algebraMap F R) r) z := by
    apply push_inj f g hr
    rw [← bd_push, fixed, e, push_push]
    rfl
  obtain ⟨a⟩ := point (F := F) R
  let p := SquareGL.map a.toRingHom r
  have pid : p.comp (SquareGL.map (algebraMap F R) r) = .id _ := by
    apply MonoidHom.ext
    intro x
    apply Units.ext
    ext i j
    exact a.commutes (x.val i j)
  refine ⟨push p (send g v), push_graded _ (send_graded g g1 hv), ?_,
    (push_cost _ _).trans ((Finset.card_le_card
      (Finsupp.mapDomain_support (f := Slat.map g))).trans (Finset.card_image_le.trans hc))⟩
  rw [bd_push, eq, push_push, pid, push_id]

theorem invariant (f : F →+* E) (z : Chain (SquareGL F r)) :
    Filled d k (push (SquareGL.map f r) z) ↔ Filled d k z := by
  let _ := f.toAlgebra
  refine ⟨fun h => reflect (F := F) (E := E) h, ?_⟩
  rintro ⟨v, hv, e, hc⟩
  exact ⟨push (SquareGL.map f r) v, push_graded _ hv, (bd_push _ _).trans (congrArg _ e),
    (push_cost _ _).trans hc⟩

theorem boundary (f : F →+* E) {z : Chain (SquareGL F r)}
    (h : push (SquareGL.map f r) z ∈ Boundary (SquareGL E r) d) :
    z ∈ Boundary (SquareGL F r) d := by
  obtain ⟨v, hv, e⟩ := h
  obtain ⟨y, hy, he, _⟩ := (invariant (d := d) (k := v.support.card) f z).mp
    ⟨v, hv, e, le_rfl⟩
  exact ⟨y, hy, he⟩

open Cardinal in
theorem countable_closure (k : Type) [Field k] [Countable k] :
    Countable (AlgebraicClosure k) :=
  mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max k (AlgebraicClosure k)).trans
    (max_le mk_le_aleph0 le_rfl))

#print axioms reflect
#print axioms invariant
#print axioms boundary
#print axioms countable_closure

end WeightProof.Specialize

import CosetColors
import WedgeOverlap
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
A simultaneous avoidance condition in both directions. In rank at least
seven a ratio in the overlap, in either matrix representation, comes
from a diagonal matrix. Label input vertices by right cosets of the
diagonal torus. This factors through the exterior representation because
every kernel element is diagonal. Elementary transvections give infinitely
many distinct colors in every characteristic.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.Elimination PolyRep WeightProof.WitnessTransfer
open WeightProof.CosetColors
open scoped Classical

namespace WeightProof.BiColors

variable {F H : Type} [Field F] [Group H] {r n d : ℕ} {c : ℤ}

private def diagM (x : SquareGL F r) : Prop :=
  ∀ i j, i ≠ j → x.val i j = 0

private theorem product {x y : SquareGL F r} (hx : diagM x) (hy : diagM y) :
    diagM (x * y) := by
  intro i j h
  rw [Units.val_mul, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : i = k
  · subst k
    rw [hy i j h, mul_zero]
  · rw [hx i k hk, zero_mul]

private theorem line (T : Finset (Fin r)) (x : Fˣ) : diagM (Torus.line F T x) := by
  intro i j h
  rw [Torus.entry, ite_eq_right h]

private theorem kernel (hr : 7 ≤ r) {x : SquareGL F r} (h : x ∈ ((wedge r).gl F).ker) :
    diagM x := by
  intro i j he
  rcases WedgeKernel.sign (by omega) x h with h | h <;> simp [h, he]

private def label (L : SquareGL F r →* H) (h : H) : Set (SquareGL F r) :=
  {k | ∃ g, L g = h ∧ diagM (k * g⁻¹)}

private theorem mem {L : SquareGL F r →* H} (hk : ∀ x ∈ L.ker, diagM x)
    (x y : SquareGL F r) : x ∈ label L (L y) ↔ diagM (x * y⁻¹) := by
  constructor
  · rintro ⟨g, hg, hd⟩
    have hg' := hk (g * y⁻¹) (by rw [MonoidHom.mem_ker, map_mul, hg, map_inv, mul_inv_cancel])
    simpa only [mul_assoc, inv_mul_cancel_left] using product hd hg'
  · exact fun h => ⟨y, rfl, h⟩

private def shear {i j : Fin r} (h : i ≠ j) (x : F) : SquareGL F r where
  val := Matrix.transvection i j x
  inv := Matrix.transvection i j (-x)
  val_inv := by rw [Matrix.transvection_mul_transvection_same i j h, add_neg_cancel,
    Matrix.transvection_zero]
  inv_val := by rw [Matrix.transvection_mul_transvection_same i j h, neg_add_cancel,
    Matrix.transvection_zero]

private theorem colors [Infinite F] {L : SquareGL F r →* H} (hr : 7 ≤ r)
    (hk : ∀ x ∈ L.ker, diagM x) : Fresh.Config (label L ∘ L) := by
  constructor
  · let i : Fin r := ⟨0, by omega⟩
    let j : Fin r := ⟨1, by omega⟩
    have h : i ≠ j := by simp [i,j]
    let f (x : F) := label L (L (shear h x))
    have hi : Function.Injective f := by
      intro x y he
      have hh : shear h x ∈ f y := by
        rw [← he]
        apply (mem hk _ _).mpr
        rw [mul_inv_cancel]
        intro a b hab
        simp [hab]
      have hd := (mem hk _ _).mp hh i j h
      change (Matrix.transvection i j x * Matrix.transvection i j (-y)) i j = 0 at hd
      rw [Matrix.transvection_mul_transvection_same i j h, Matrix.transvection,
        Matrix.add_apply, Matrix.one_apply, ite_eq_right h,
        Matrix.single_apply_same, zero_add, ← sub_eq_add_neg] at hd
      exact sub_eq_zero.mp hd
    intro S
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (Set.infinite_range_of_injective hi).exists_notMem_finset S
    exact ⟨shear h x, hx⟩
  intro a
  let e (S : Set (SquareGL F r)) := {k | k * a⁻¹ ∈ S}
  refine ⟨e, ?_, ?_⟩
  · intro S T he
    ext k
    have he' := Set.ext_iff.mp he (k * a)
    simpa [e] using he'
  intro x
  ext k
  change k ∈ label L (L (x * a)) ↔ k * a⁻¹ ∈ label L (L x)
  rw [mem hk, mem hk, mul_inv_rev, mul_assoc]

private theorem avoid {L : SquareGL F r →* H} {z : Chain (SquareGL F r)}
    (hk : ∀ x ∈ L.ker, diagM x) (hz : z ∈ Graded _ d)
    (hg : Fresh.Good (label L ∘ L) d z)
    (x y : SquareGL F r) (s : Slat (SquareGL F r)) (hs : s ∈ z.support)
    (hx : x ∈ entries s) (hy : y ∈ entries s)
    (hd : diagM (x * y⁻¹)) (he : diagM (y * x⁻¹)) : x = y := by
  have hlen : s.len = d := ((Finsupp.mem_supported _ _).mp hz hs).1
  have bound := entries_le s
  have hh := hg s hs
  rw [entries_map] at hh
  have eq : ((entries s).image (label L ∘ L)).card = (entries s).card :=
    le_antisymm Finset.card_image_le (by omega)
  apply Finset.card_image_iff.mp eq hx hy
  ext k
  simp only [Function.comp_apply, mem hk]
  constructor
  · intro h
    simpa only [mul_assoc, inv_mul_cancel_left] using product h hd
  · intro h
    simpa only [mul_assoc, inv_mul_cancel_left] using product h he

private theorem split [Infinite F] {L J : SquareGL F r →* H}
    {z : Chain (SquareGL F r)} {a : Chain (SquareGL F r × SquareGL F r)} {b : Chain H}
    (hr : 7 ≤ r) (hj : Function.Injective J) (hk : ∀ x ∈ L.ker, diagM x)
    (hl : ∀ x, L x ∈ J.range → diagM x) (hi : ∀ x, J x ∈ L.range → diagM x)
    (ht : Witness d L J c z a b) :
    ∃ z' a' b', Witness d L J c z' a' b' ∧ FreshCircuits.Clean d L z' a' b' ∧
      Separated L J z' ∧ Separated J L z' ∧ z - z' ∈ Boundary _ d := by
  obtain ⟨Z, A, B, h, hc, hg, hb⟩ :=
    FreshCircuits.colored (label L) hj (colors hr hk) ht
  have sep {P Q : SquareGL F r →* H} (he : ∀ x, P x ∈ Q.range → diagM x) :
      Separated P Q Z := by
    intro s hs x hx y hy hm
    have hm' := Q.range.inv_mem hm
    rw [← map_inv, mul_inv_rev, inv_inv] at hm'
    exact avoid hk h.1 hg x y s hs hx hy (he _ hm) (he _ hm')
  exact ⟨Z,A,B,h,hc,sep hl,sep hi,hb⟩

variable (F : Type) [Field F] [Infinite F]

/-- Every cycle edge avoids the other image, in both directions,
also when the exterior witness has been padded to higher rank. -/
theorem reduce (u : r ≤ n) (v : wedgeRank r ≤ n) (hr : 7 ≤ r)
    {z : Chain (SquareGL F r)} {a : Chain (SquareGL F r × SquareGL F r)}
    {b : Chain (SquareGL F n)}
    (ht : Witness d (liftWedge F v) (SquareGL.pad F u) c z a b) :
    ∃ z' a' b', Witness d (liftWedge F v) (SquareGL.pad F u) c z' a' b' ∧
      FreshCircuits.Clean d (liftWedge F v) z' a' b' ∧
      Separated (liftWedge F v) (SquareGL.pad F u) z' ∧
      Separated (SquareGL.pad F u) (liftWedge F v) z' ∧ z - z' ∈ Boundary _ d := by
  have j := (rank_lt (r := r) (by omega)).le
  have eq {x y : SquareGL F r}
      (he : liftWedge F v x = SquareGL.pad F u y) :
      (wedge r).gl F x = SquareGL.pad F j y := by
    apply Scalar.pad_injective F v
    rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, SquareGL.pad_comp_pad]
    exact he
  refine split hr (Scalar.pad_injective F u) ?_ ?_ ?_ ht
  · intro x hx
    apply kernel hr
    rw [MonoidHom.mem_ker]
    apply Scalar.pad_injective F v
    rw [map_one]
    exact hx
  · rintro x ⟨y, hy⟩
    obtain ⟨p, hp⟩ := WedgeOverlap.lifts hr j
    obtain ⟨t, ht⟩ := (hp F).2.2 x ⟨y, (eq hy.symm).symm⟩
    rw [MonoidHom.comp_apply] at ht
    have hk : x * (Torus.line F {p} t)⁻¹ ∈ ((wedge r).gl F).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ht, mul_inv_cancel]
    simpa using product (kernel hr hk) (line {p} t)
  · rintro y ⟨x, hx⟩
    obtain ⟨S, _, hS⟩ := WedgeOverlap.contained hr j
    obtain ⟨t, rfl⟩ := hS F y ⟨x, eq hx⟩
    exact line S t

theorem reduce_wedge (u : r ≤ wedgeRank r) (hr : 7 ≤ r)
    {z : Chain (SquareGL F r)} {a : Chain (SquareGL F r × SquareGL F r)}
    {b : Chain (SquareGL F (wedgeRank r))}
    (ht : Witness d ((wedge r).gl F) (SquareGL.pad F u) c z a b) :
    ∃ z' a' b', Witness d ((wedge r).gl F) (SquareGL.pad F u) c z' a' b' ∧
      FreshCircuits.Clean d ((wedge r).gl F) z' a' b' ∧
      Separated ((wedge r).gl F) (SquareGL.pad F u) z' ∧
      Separated (SquareGL.pad F u) ((wedge r).gl F) z' ∧ z - z' ∈ Boundary _ d := by
  have eq : liftWedge F (r := r) le_rfl = (wedge r).gl F := by
    rw [liftWedge, SquareGL.pad_refl, MonoidHom.id_comp]
  rw [← eq] at ht ⊢
  exact reduce F u le_rfl hr ht

#print axioms reduce
#print axioms reduce_wedge

end WeightProof.BiColors

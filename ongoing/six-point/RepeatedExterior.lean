import Four
import Diagonal

/-!
The exterior equation restricted to tuples with many distinct vertices.
The first map cannot raise the number of vertices, and the inclusion
preserves it. A coefficient of absolute value greater than one forces the
high part of the target to vanish if the exterior boundary has none.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof SixPoint.Four
open scoped Classical

namespace SixPoint.RepeatedExterior

variable {G H : Type} [Group G] [Group H] {d : ℕ}

/-- A bound on the number of distinct vertices passes from the exterior
boundary to the input. In degree d the threshold d detects all tuples
with a repeated vertex. No bound on the coefficients of z is required. -/
theorem repeated {L J : G →* H} {c : ℤ} {z : Chain G} {b : Chain H}
    (hj : Function.Injective J) (hc : 2 ≤ c.natAbs)
    (eb : bd b = push L z - (c : ℚ) • push J z)
    (hb : ∀ t ∈ (bd b).support, (entries t).card ≤ d) :
    ∀ s ∈ z.support, (entries s).card ≤ d := by
  let P (s : Slat G) := d < (entries s).card
  let y := z.filter P
  let x := z.filter (fun s => ¬ P s)
  have he : y + x = z := Finsupp.filter_add_filter_not z P
  have inj : Function.Injective (Slat.map J) := by
    obtain ⟨r, hr⟩ := hj.exists_leftInverse
    refine Function.LeftInverse.injective (g := Slat.map r) (fun s => ?_)
    rw [map_map, hr.id, map_id]
  have entry (s : Slat G) (hs : s ∈ y.support) :
      push L y (s.map J) = (c : ℚ) * y s := by
    rw [show y = z.filter P from rfl, Finsupp.support_filter] at hs
    have hu := (Finset.mem_filter.mp hs).2
    have hv : d < (entries (s.map J)).card := by
      rw [Diagonal.entries_map, Finset.card_image_of_injective _ hj]
      exact hu
    have hz : bd b (s.map J) = 0 := Finsupp.notMem_support_iff.mp
      (fun h => hv.not_ge (hb _ h))
    have hx : push L x (s.map J) = 0 := by
      by_contra hn
      have hh : s.map J ∈ (x.mapDomain (Slat.map L)).support := Finsupp.mem_support_iff.mpr hn
      obtain ⟨t, ht, h⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hh)
      rw [show x = z.filter (fun s => ¬ P s) from rfl, Finsupp.support_filter] at ht
      rw [← h, Diagonal.entries_map] at hv
      exact (Finset.mem_filter.mp ht).2 (hv.trans_le Finset.card_image_le)
    have hJ : push J z (s.map J) = y s :=
      (Finsupp.mapDomain_apply_of_injective inj z s).trans
        (Finsupp.filter_apply_pos _ _ hu).symm
    rw [eb, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hJ, sub_eq_zero,
      ← he, map_add, Finsupp.add_apply, hx, add_zero] at hz
    exact hz
  have norm : |(c : ℚ)| * norm₁ y ≤ norm₁ y := by
    calc
      _ = ∑ t ∈ y.support.image (Slat.map J), |push L y t| := by
        rw [norm₁, Finset.mul_sum, Finset.sum_image inj.injOn]
        exact Finset.sum_congr rfl fun s hs => by rw [entry s hs, abs_mul]
      _ ≤ norm₁ (push L y) := norm_restrict ..
      _ ≤ norm₁ y := norm_map (Slat.map L) y
  have hlarge : (1 : ℚ) < |(c : ℚ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ← Nat.cast_one (R := ℚ)]
    exact Nat.cast_lt.mpr hc
  intro s hs
  by_contra! h
  have hn : y ≠ 0 := Finsupp.support_nonempty_iff.mp ⟨s, by
    rw [show y = z.filter P from rfl, Finsupp.support_filter]
    exact Finset.mem_filter.mpr ⟨hs, h⟩⟩
  exact norm.not_gt (lt_mul_of_one_lt_left (norm_pos hn) hlarge)

#print axioms repeated

end SixPoint.RepeatedExterior

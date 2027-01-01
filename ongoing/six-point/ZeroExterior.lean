import ImageRange
import Singleton
import Simultaneous

/-!
The degree-eight exterior coefficient vanishes. A repeated-vertex image
can be filled inside the image subgroup and lifted through the finite
kernel. For a single exterior simplex, a surviving face with distinct
vertices instead forces its raw face heads into the same subgroup.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open PolyRep SixPoint SixPoint.Elimination
open scoped Classical

namespace WeightProof.ZeroExterior

open Growth Simultaneous

variable {G H : Type} [Group G] [Group H] {d m k : ℕ} {z : Chain G} {b : Chain H}

/-- Support cost when the image fills with at most r terms. -/
def cost (d m k r : ℕ) := (m + r * (d+2)) * KernelPrism.price k d + r

/-- No size or label restriction on the exterior witness is needed if
every surviving boundary face has a repeated vertex. The construction
works for any group homomorphism of bounded finite kernel. -/
theorem repeated (L : G →* H) [Fintype L.ker] (hk : Fintype.card L.ker ≤ k)
    (hz : z ∈ Cycle G d) (hs : z.support.card ≤ m) (eb : bd b = push L z)
    (hb : ∀ t ∈ (bd b).support, (entries t).card ≤ d) :
    Filled d (cost d m k (m * Degenerate.price d)) z := by
  let i := L.range.subtype
  let y := push L.rangeRestrict z
  have he : push i y = bd b := by
    rw [eb, show y = push L.rangeRestrict z from rfl, push_push]
    rfl
  have hi : Function.Injective i := L.range.subtype_injective
  have inj : Function.Injective (Slat.map i) := by
    obtain ⟨r, hr⟩ := hi.exists_leftInverse
    refine Function.LeftInverse.injective (g := Slat.map r) (fun s => ?_)
    rw [map_map, hr.id, map_id]
  have hy : ∀ s ∈ y.support, (entries s).card ≤ d := by
    intro s h
    have hm : s.map i ∈ (bd b).support := by
      rw [← he, Finsupp.mem_support_iff]
      have h' : push i y (s.map i) = y s := Finsupp.mapDomain_apply_of_injective inj y s
      rw [h']
      exact Finsupp.mem_support_iff.mp h
    have h' := hb _ hm
    rwa [Diagonal.entries_map, Finset.card_image_of_injective _ hi] at h'
  obtain ⟨v, hv, ev, sv⟩ := Degenerate.fill (push_cycle L.rangeRestrict hz) hy
  have sm : v.support.card ≤ m * Degenerate.price d :=
    sv.trans (Nat.mul_le_mul_right _ ((AbelianGrowth.push_cost ..).trans hs))
  let _ : Fintype L.rangeRestrict.ker := by rw [MonoidHom.ker_rangeRestrict]; infer_instance
  have hk' : Fintype.card L.rangeRestrict.ker ≤ k := by
    rw [← Nat.card_eq_fintype_card, MonoidHom.ker_rangeRestrict, Nat.card_eq_fintype_card]
    exact hk
  obtain ⟨w, hw, ew, sw⟩ := KernelPrism.lift_fill L.rangeRestrict k hk' hz hv ev
    (fun t _ => L.rangeRestrict_surjective t)
  exact ⟨w, hw, ew, sw.trans (Nat.add_le_add (Nat.mul_le_mul_right _
    (Nat.add_le_add hs (Nat.mul_le_mul_right _ sm))) sm)⟩

private theorem image (L : G →* H) (eb : bd b = push L z) :
    ∀ t ∈ (bd b).support, ∀ x ∈ entries t, x ∈ L.range := by
  rw [eb]
  intro t ht x hx
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (show t ∈ (z.mapDomain (Slat.map L)).support from ht))
  rw [Diagonal.entries_map] at hx
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨g, rfl⟩

/-- In weight four a single exterior simplex suffices for a uniform
bound over the original field. There is no restriction on the vertices
of that simplex or on the size of the diagonal witness. -/
theorem single (m : ℕ) :
    ∃ B, ∀ (F : Type) [Field F] (z : Chain (SquareGL F 8)) a b,
      Test (pad 3 (by decide)) 3 z a b → z.support.card ≤ m → a.support.card ≤ m →
      b.support.card ≤ 1 → Filled 8 B z := by
  refine ⟨max (cost 8 m 2 (m * Degenerate.price 8)) (cost 8 m 2 1), ?_⟩
  intro F inst z a b ht sz _ sb
  obtain ⟨hg, _, hb, ec, _, eb⟩ := ht
  have hz : z ∈ Cycle (SquareGL F 8) 8 := ⟨hg, ec⟩
  let L := (wedge 8).gl F
  have hc : ((degree 3 : ℕ) : ℤ) - 2^3 = 0 := by decide
  rw [hc, Int.cast_zero, zero_smul, sub_zero] at eb
  obtain ⟨fin, hk⟩ := WedgeKernel.small F 8 (by decide)
  by_cases h : ∀ t ∈ (bd b).support, (entries t).card ≤ 8
  · obtain ⟨v, hv, ev, sv⟩ := repeated L hk hz sz eb h
    exact ⟨v, hv, ev, le_max_of_le_left sv⟩
  push Not at h
  have hh := Singleton.heads L.range L.range (d := 8) (by decide) hb sb
    (fun s hs => .inl (image L eb s hs)) h
  obtain ⟨v, hv, ev, sv⟩ := Retraction.image_heads L hk hz hb eb (hh.elim id id)
  exact ⟨v, hv, ev, le_max_of_le_right (sv.trans (Nat.add_le_add (Nat.mul_le_mul_right _
    (Nat.add_le_add sz (Nat.mul_le_mul_right _ sb))) sb))⟩

#print axioms repeated
#print axioms single

end WeightProof.ZeroExterior

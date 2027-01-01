import OddFace

/-!
# Uniqueness of a face supported on a subgroup

Two different deletions cover the original tuple and share a vertex in degree
at least two. If both lie in right cosets of the same subgroup, the common
vertex identifies the two cosets, including for tuples with repetitions.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.SmallBudget WeightProof
open scoped Classical

namespace WeightProof.PureFace

variable {X : Type}

private theorem unique_omission {s t u : Slat X} (ht : s.Touches t) (hu : s.Touches u)
    {x : X} (hs : x ∈ entries s) (hxt : x ∉ entries t) (hxu : x ∉ entries u) : t = u := by
  induction ht generalizing u with
  | first v s =>
    have e := (Finset.mem_insert.mp hs).resolve_right hxt
    subst v
    cases hu with
    | first => rfl
    | second | later => simp [entries] at hxu
  | second v w =>
    simp [entries] at hs hxt
    have e := hs.resolve_left hxt
    subst w
    cases hu with
    | first => simp [entries] at hxu
    | second => rfl
    | later _ h => cases h
  | later v h ih =>
    simp only [entries, Finset.mem_insert, not_or] at hs hxt
    have hs' := hs.resolve_left hxt.1
    cases hu with
    | first => exact (hxu hs').elim
    | second => cases h
    | later _ h' =>
      exact congrArg (add v) (ih h' hs' hxt.2 (fun hx => hxu (Finset.mem_insert_of_mem hx)))

private theorem common {s a b : Slat X} (ha : s.Touches a) (hb : s.Touches b)
    (hs : 2 ≤ s.len) : ∃ x ∈ entries a, x ∈ entries b := by
  simp only [mem_entries]
  cases ha with
  | first v s =>
    cases hb with
    | first => exact ⟨_, vertex_head _, vertex_head _⟩
    | second => simp [len] at hs
    | later _ h => exact ⟨_, vertex_up h (vertex_head _), .inr (vertex_head _)⟩
  | second => simp [len] at hs
  | later v h =>
    cases hb with
    | first => exact ⟨_, .inr (vertex_head _), vertex_up h (vertex_head _)⟩
    | second => simp [len] at hs
    | later => exact ⟨v, .inl rfl, .inl rfl⟩

private theorem same_raw {H : Type} [Group H] {U : Subgroup H}
    {s a b : Slat H} (hs : 2 ≤ s.len) (hh : s.head = 1) (hn : ¬ ∀ x ∈ entries s, x ∈ U)
    (ha : s.Touches a) (hb : s.Touches b)
    (hlt : ∀ x ∈ entries a.core, x ∈ U) (hlv : ∀ x ∈ entries b.core, x ∈ U) : a = b := by
  obtain ⟨x, hxa, hxb⟩ := common ha hb hs
  have rel (p : Slat H) (h : ∀ z ∈ entries p.core, z ∈ U) (hx : x ∈ entries p)
      (y : H) (hy : y ∈ entries p) : y * x⁻¹ ∈ U := by
    have H' (z) (hz : z ∈ entries p) : z * p.head⁻¹ ∈ U := by
      apply h
      rw [core, tag, entries_map]
      exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
    simpa [mul_inv_rev, ← mul_assoc] using U.mul_mem (H' y hy) (U.inv_mem (H' x hx))
  by_contra he
  have all (y : H) (hy : y ∈ entries s) : y * x⁻¹ ∈ U := by
    by_cases hya : y ∈ entries a
    · exact rel a hlt hxa y hya
    apply rel b hlv hxb
    by_contra hyb
    exact he (unique_omission ha hb hy hya hyb)
  have h1 := all s.head (mem_entries.mpr (vertex_head s))
  rw [hh, one_mul] at h1
  exact hn (fun y hy => by simpa using U.mul_mem (all y hy) (U.inv_mem h1))

theorem unique {H : Type} [Group H] {d : ℕ} (hd : 2 ≤ d) (U : Subgroup H)
    (s : Slat H) (hs : s.len = d+1) (hh : s.head = 1) (hn : ¬ ∀ x ∈ entries s, x ∈ U)
    (t v : Slat H) (ht : t ∈ (bd (one s)).support) (hv : v ∈ (bd (one s)).support)
    (hlt : ∀ x ∈ entries t, x ∈ U) (hlv : ∀ x ∈ entries v, x ∈ U) : t = v := by
  have get {p : Slat H} (hp : p ∈ (bd (one s)).support) : ∃ a, s.Touches a ∧ a.core = p := by
    rw [Finsupp.mem_support_iff, bd_one, ofIntegral_apply, Int.cast_ne_zero] at hp
    obtain ⟨a, h, e⟩ := of_delta hp
    exact ⟨a, touches_bord h, e⟩
  obtain ⟨a, ha, rfl⟩ := get ht
  obtain ⟨b, hb, rfl⟩ := get hv
  exact congrArg core (same_raw (by omega) hh hn ha hb hlt hlv)

/-- The outside vertex has to be omitted. For a face with distinct
vertices this forces both full cardinality and a unit coefficient. -/
theorem high {H : Type} [Group H] {d : ℕ} (hd : 3 ≤ d) (U : Subgroup H)
    (s : Slat H) (hs : s.len = d) (hh : s.head = 1) (hn : ¬ ∀ x ∈ entries s, x ∈ U)
    (t : Slat H) (ht : t ∈ (bd (one s)).support) (hlt : ∀ x ∈ entries t, x ∈ U)
    (hi : d ≤ (entries t).card) : d < (entries s).card ∧ |bd (one s) t| ≤ (1 : ℚ) := by
  rw [Finsupp.mem_support_iff, bd_one, ofIntegral_apply, Int.cast_ne_zero] at ht
  obtain ⟨a, ha, rfl⟩ := of_delta ht
  have ha' := touches_bord ha
  constructor
  · rw [core, tag, entries_map, Finset.card_image_of_injective _ (fun _ _ => mul_right_cancel)] at hi
    refine hi.trans_lt (Finset.card_lt_card ⟨fun _ h => mem_entries.mpr
      (vertex_up ha' (mem_entries.mp h)), ?_⟩)
    intro he
    have inside (y : H) (hy : y ∈ entries s) : y * a.head⁻¹ ∈ U := by
      apply hlt
      rw [core, tag, entries_map]
      exact Finset.mem_image.mpr ⟨y, he hy, rfl⟩
    have h1 := inside s.head (mem_entries.mpr (vertex_head s))
    rw [hh, one_mul] at h1
    exact hn (fun y hy => by simpa using U.mul_mem (inside y hy) (U.inv_mem h1))
  rw [bd_one, ofIntegral_apply, delta, Finsupp.mapDomain_apply,
    Finsupp.sum, Finset.sum_eq_single_of_mem a (Finsupp.mem_support_iff.mpr ha),
    Finsupp.single_eq_same, abs_le]
  · exact_mod_cast OddFace.raw_bound s a
  intro b hb hne
  refine Finsupp.single_eq_of_ne ?_
  intro he
  exact hne (same_raw (by omega) hh hn (touches_bord (Finsupp.mem_support_iff.mp hb)) ha'
    (by rwa [← he]) hlt)

#print axioms unique
#print axioms high

end WeightProof.PureFace

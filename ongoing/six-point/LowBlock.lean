import MixedFaces
import FaceCount

/-!
A degree-five simplex attaining maximum coset size three in all three
directions has six distinct vertices. Its surviving faces cannot cancel
against simplices having a pure face.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.SmallBudget SixPoint.MixedFaces WeightProof
open scoped Classical

namespace SixPoint.LowBlock

variable {G : Type} [Group G]

private theorem union_count {s : Slat (G × G)} {i j k : Fin 3} {a b c : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : large i a s) (hj : large j b s) (hk : large k c s) :
    a + b + c ≤ (entries s).card + 3 := by
  obtain ⟨E, hE, h₁, pE⟩ := hi
  obtain ⟨F, hF, h₂, pF⟩ := hj
  obtain ⟨K, hK, h₃, pK⟩ := hk
  have meet_one {u v : Fin 3} {A B : Finset (G × G)} (hne : u ≠ v)
      (hA : ∀ x ∈ A, ∀ y ∈ A, same u x y) (hB : ∀ x ∈ B, ∀ y ∈ B, same v x y) :
      (A ∩ B).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨hxi, hxj⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyi, hyj⟩ := Finset.mem_inter.mp hy
    exact meet hne (hA x hxi y hyi) (hB x hxj y hyj)
  have he := Finset.card_union_add_card_inter E F
  have hf := Finset.card_union_add_card_inter (E ∪ F) K
  have h₄ : ((E ∪ F) ∩ K).card ≤ 2 := by
    rw [Finset.union_inter_distrib_right]
    exact (Finset.card_union_le ..).trans
      (Nat.add_le_add (meet_one hik pE pK) (meet_one hjk pF pK))
  have h₅ := meet_one hij pE pF
  have h₆ := Finset.card_le_card (Finset.union_subset (Finset.union_subset hE hF) hK)
  omega

theorem cover {s : Slat (G × G)} (h : ∀ i, large i 3 s) : 6 ≤ (entries s).card := by
  have := union_count (by decide) (by decide) (by decide) (h 0) (h 1) (h 2)
  omega

theorem conflict {s : Slat (G × G)} {i j k : Fin 3} (hs : s.len = 5)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : large i 4 s) (hj : large j 3 s) (hk : large k 3 s) : False := by
  have := union_count hij hik hjk hi hj hk
  have := entries_le s
  omega

private theorem survives {w : Slat G} (h₁ : w.head = 1) (hl : w.len = 5)
    (hc : 6 ≤ (entries w).card) : ∃ t, w.Touches t ∧ bd (one w) t.core ≠ 0 := by
  cases w with
  | tip => simp [len] at hl
  | add v w =>
    change v = 1 at h₁
    subst v
    rw [len] at hl
    have hc' : w.len < (entries w).card := by
      have := hc.trans (Finset.card_insert_le (1:G) (entries w))
      omega
    have h := (FaceCount.raw_distinct w).2 hc' (by omega)
    have hex : ∃ u ∈ (raw (one w)).support, add 1 u ≠ w.core := by
      by_contra! h'
      have hs : (raw (one w)).support.card ≤ 1 := Finset.card_le_one.mpr
        (fun x hx y hy => (add.inj ((h' x hx).trans (h' y hy).symm)).2)
      omega
    obtain ⟨u, hu, hn⟩ := hex
    have ht := Finsupp.mem_support_iff.mp hu
    have hu' := ht
    rw [raw_one, ofIntegral_apply, Int.cast_ne_zero] at hu'
    refine ⟨add 1 u, .later _ (touches_bord hu'), ?_⟩
    have hn' (x : Chain G) : N (cone 1 x) = cone 1 x := by
      rw [expand x]
      simp only [map_sum, map_smul, cone_one, N_one, show ∀ y : Slat G, (add 1 y).core =
        add 1 y from fun _ => core_of_head rfl]
    have he : cone 1 (raw (one w)) (add 1 u) = raw (one w) u :=
      Finsupp.mapDomain_apply_of_injective (f := add 1) (fun _ _ h => (add.inj h).2) _ _
    rw [core_of_head (t := add 1 u) rfl, bd_eq, ← cone_one, raw_cone, ε_one, aug_eq,
      ite_eq_right (by omega : w.len ≠ 0), Int.cast_zero, zero_smul, sub_zero, map_sub, N_one,
      hn', Finsupp.sub_apply, he, one, Finsupp.single_eq_of_ne hn, zero_sub, neg_ne_zero]
    exact ht

private theorem five {w t : Slat G} (hc : 6 ≤ (entries w).card) (ht : w.Touches t) :
    5 ≤ (entries t.core).card := by
  obtain ⟨x, hx⟩ := missing ht
  have h : entries w ⊆ insert x (entries t) := fun y hy =>
    Finset.mem_insert.mpr ((hx y (mem_entries.mp hy)).imp_right mem_entries.mpr)
  rw [core, tag, entries_map, Finset.card_image_of_injective _ (fun _ _ => mul_right_cancel)]
  have := hc.trans ((Finset.card_le_card h).trans (Finset.card_insert_le ..))
  omega

private theorem four {s t u : Slat (G × G)} {i : Fin 3}
    (ht : s.Touches t) (hp : ∀ x ∈ entries t, ∀ y ∈ entries t, same i x y)
    (hu : s.Touches u) (hc : 5 ≤ (entries u.core).card) :
    large i 4 u.core := by
  obtain ⟨x, hx⟩ := missing ht
  rw [core, tag, entries_map, Finset.card_image_of_injective _ (fun _ _ => mul_right_cancel)] at hc
  have he : (entries u).erase x ⊆ entries t := by
    intro y hy
    obtain ⟨hne, hy'⟩ := Finset.mem_erase.mp hy
    exact mem_entries.mpr ((hx y (vertex_up hu (mem_entries.mp hy'))).resolve_left hne)
  apply translate (s := u) (a := u.head⁻¹)
  refine ⟨(entries u).erase x, Finset.erase_subset _ _, ?_, fun y hy z hz =>
    hp y (he hy) z (he hz)⟩
  rw [Finset.card_erase_eq_ite]
  split <;> omega

/-- A single low simplex cannot coexist with pure faces for all the
remaining simplices of a degree-four diagonal witness. -/
theorem exclude {a : Chain (G × G)} {z : Chain G} {w : Slat (G × G)}
    (ha : a ∈ Graded _ 5)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hw : w ∈ a.support) (hl : ∀ i, large i 3 w ∧ ¬ large i 4 w)
    (hall : ∀ s ∈ a.support, s ≠ w → ∃ i, large i 4 s ∧ mixed i s ∧
      ∃ t, s.Touches t ∧ ∀ x ∈ entries t, ∀ y ∈ entries t, same i x y) : False := by
  have h₆ := cover (fun i => (hl i).1)
  obtain ⟨hlw, h₁⟩ := (Finsupp.mem_supported _ _).mp ha hw
  obtain ⟨t, ht, hn⟩ := survives h₁ hlw h₆
  have h₅ := five h₆ ht
  have low (i : Fin 3) : ¬ large i 4 t.core := fun h => (hl i).2 (face_up ht h)
  have vanish (i : Fin 3) : push (inc G i) z t.core = 0 := by
    by_contra h
    obtain ⟨v, _, e⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
      (f := Slat.map (inc G i)) (s := z) (Finsupp.mem_support_iff.mpr h))
    refine low i ⟨entries t.core, Finset.Subset.refl _, by omega, ?_⟩
    rw [← e]
    exact fun _ hx _ hy => on_inc i v hx hy
  have hv : bd a t.core = 0 := by
    change bd a = push (inc G 0) z - push (inc G 1) z - push (inc G 2) z at ea
    rw [ea, Finsupp.sub_apply, Finsupp.sub_apply, vanish, vanish, vanish, sub_zero, sub_zero]
  have other (s : Slat (G × G)) (hs : s ∈ a.support) (hne : s ≠ w) :
      bd (one s) t.core = 0 := by
    by_contra h
    obtain ⟨i, _, _, v, hv', hp⟩ := hall s hs hne
    rw [bd_one, ofIntegral_apply, Int.cast_eq_zero] at h
    obtain ⟨u, hu, e⟩ := of_delta h
    apply low i
    rw [← e] at h₅ ⊢
    exact four hv' hp (touches_bord hu) h₅
  rw [expand a, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem w hw,
    map_smul, Finsupp.smul_apply, smul_eq_mul] at hv
  · exact mul_ne_zero (Finsupp.mem_support_iff.mp hw) hn hv
  · intro s hs hne
    rw [map_smul, Finsupp.smul_apply, other s hs hne, smul_zero]

#print axioms cover
#print axioms conflict
#print axioms exclude

end SixPoint.LowBlock

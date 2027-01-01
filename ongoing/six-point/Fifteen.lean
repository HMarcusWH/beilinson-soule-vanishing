import Fourteen
import Seven

/-!
When an even cycle has at most three terms on at least three vertices,
a full simplex forces a gap at vertex count three. Split off the low
terms before invoking the three-term theorem. Apply this argument after
subtracting the pure contribution in a sparse direction.
-/
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.PureCut WeightProof
open scoped Classical

namespace SixPoint.Fifteen

variable {G : Type} [Group G] {d : ℕ} {a : Chain (G × G)} {z : Chain G}

theorem three_high (hd : 4 ≤ d) (he : Even d) (hz : z ∈ Cycle G d)
    (hs : (z.support.filter (Diagonal.count 3)).card ≤ 3) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧ v.support.card ≤
      ThreeCycle.bound d + z.support.card * Degenerate.price d := by
  by_cases h : ∀ t ∈ z.support, (entries t).card ≤ d
  · obtain ⟨v,hv,ev,cv⟩ := Degenerate.fill hz h
    exact ⟨v,hv,ev,cv.trans (Nat.le_add_left ..)⟩
  push Not at h
  obtain ⟨s,hz',hf⟩ := h
  have hw := EvenFaces.lower_bound hd he hz hz' hf
  have sub : z.support.filter (Diagonal.count d) ⊆ z.support.filter (Diagonal.count 3) := by
    intro t ht
    obtain ⟨ht,hh⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨ht,(show 3 ≤ d by omega).trans hh⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  have gap (t) (ht : t ∈ z.support) : (entries t).card + 2 ≤ 4 ∨ 4 ≤ (entries t).card := by
    by_cases h3 : 3 ≤ (entries t).card
    · have h' : t ∈ z.support.filter (Diagonal.count d) := by
        rw [eq]
        exact Finset.mem_filter.mpr ⟨ht,h3⟩
      exact .inr (hd.trans (Finset.mem_filter.mp h').2)
    omega
  obtain ⟨hy,hx⟩ := LowTarget.split hz gap
  have small : (z.filter (Diagonal.count 4)).support.card ≤ 3 := by
    rw [Finsupp.support_filter]
    refine le_trans (Finset.card_le_card ?_) hs
    intro t ht
    obtain ⟨ht,h4⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨ht, (by decide : 3 ≤ 4).trans h4⟩
  obtain ⟨v,hv,ev,cv⟩ := ThreeCycle.fill hd he hy small
  have rep (t) (ht : t ∈ (z.filter (fun t => ¬ Diagonal.count 4 t)).support) :
      (entries t).card ≤ d := by
    rw [Finsupp.support_filter] at ht
    have := (Finset.mem_filter.mp ht).2
    unfold Diagonal.count at this
    omega
  obtain ⟨u,hu,eu,cu⟩ := Degenerate.fill hx rep
  rw [Finsupp.support_filter] at cu
  refine ⟨v+u,(Graded G _).add_mem hv hu,?_,?_⟩
  · rw [map_add,ev,eu,Finsupp.filter_add_filter_not]
  · exact (Finset.card_le_card Finsupp.support_add).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add cv (cu.trans (Nat.mul_le_mul_right _ (Finset.card_filter_le ..)))))

theorem sparse (hd : 4 ≤ d) (he : Even d) (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (i : Fin 3) (hi : (sources a i).card ≤ 3) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧ v.support.card ≤ ThreeCycle.bound d + a.support.card +
      (z.support.card + a.support.card * (d+2)) * Degenerate.price d := by
  obtain ⟨v,hv,hcv,small⟩ := reduce_high (k := 3) le_rfl ha ea i
  have cv : v.support.card ≤ a.support.card := hcv.trans (Finset.card_le_card (by
    rw [part,Finsupp.support_filter]
    exact Finset.filter_subset _ _))
  have hr : z - bd v ∈ Cycle G d := (Cycle G _).sub_mem hz (boundary_le ⟨v,hv,rfl⟩)
  obtain ⟨u,hu,eu,cu⟩ := three_high hd he hr (small.trans hi)
  have hc : (z - bd v).support.card ≤ z.support.card + a.support.card * (d+2) := by
    refine (Cone.sub_bound z (bd v)).trans (Nat.add_le_add (le_refl _) ?_)
    rw [bd_eq]
    exact (Cone.map_bound core _).trans ((Cone.raw_bound (graded_le hv)).trans
      (Nat.mul_le_mul_right _ cv))
  refine ⟨u+v,(Graded G _).add_mem hu hv,by rw [map_add,eu,sub_add_cancel],?_⟩
  have := Nat.mul_le_mul_right (Degenerate.price d) hc
  exact (Finset.card_le_card Finsupp.support_add).trans ((Finset.card_union_le ..).trans (by omega))

theorem fill (hd : 4 ≤ d) (he : Even d) (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hc : a.support.card < 2*d+8) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧ v.support.card ≤ ThreeCycle.bound d + a.support.card +
      (z.support.card + a.support.card * (d+2)) * Degenerate.price d := by
  by_cases h : ∀ i k, 3 ≤ k → k ≤ d → ∃ s ∈ a.support, FullFaces.crossing d k i s
  · obtain ⟨i,hi⟩ := Fourteen.few hd ha h (by omega)
    exact sparse hd he hz ha ea i hi
  push Not at h
  obtain ⟨i,k,hk,hm,hn⟩ := h
  obtain ⟨v,hv,ev,cv⟩ := FullFaces.fill (by omega) (by omega) hz ha ea hn
  exact ⟨v,hv,ev,by omega⟩

#print axioms three_high
#print axioms sparse
#print axioms fill

end SixPoint.Fifteen

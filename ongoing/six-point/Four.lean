import SmallBudget
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The cost of the exterior witness

An injective inclusion preserves the rational coefficient one-norm.
The exterior map may identify terms and can only decrease this norm.
This forces a nonempty exterior witness whenever the scalar has
absolute value greater than one and the cycle is nonzero.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Elimination
open Finset
open scoped Classical

namespace SixPoint.Four

variable {G H K : Type} {d : ℕ}

def norm₁ (x : Chain G) : ℚ := ∑ s ∈ x.support, |x s|

theorem norm_pos {z : Chain G} (hn : z ≠ 0) : 0 < norm₁ z :=
  sum_pos (fun _ hs => abs_pos.mpr (Finsupp.mem_support_iff.mp hs))
    (Finsupp.support_nonempty_iff.mpr hn)

private theorem norm_scale (q : ℚ) (z : Chain G) : norm₁ (q • z) = |q| * norm₁ z := by
  by_cases h : q = 0
  · simp [h, norm₁]
  unfold norm₁
  rw [Finsupp.support_smul_eq h, mul_sum]
  simp only [Finsupp.smul_apply, smul_eq_mul, abs_mul]

theorem norm_restrict (z : Chain G) (T : Finset (Slat G)) :
    ∑ t ∈ T, |z t| ≤ norm₁ z := by
  calc
    _ ≤ ∑ t ∈ T ∪ z.support, |z t| :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => abs_nonneg _)
    _ = _ := (sum_subset subset_union_right (by
      intro t _ ht
      rw [Finsupp.notMem_support_iff.mp ht, abs_zero])).symm

private theorem norm_sub (x y : Chain G) : norm₁ (x - y) ≤ norm₁ x + norm₁ y := by
  calc
    _ ≤ ∑ s ∈ (x - y).support, (|x s| + |y s|) := sum_le_sum (fun _ _ => abs_sub ..)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add (norm_restrict ..) (norm_restrict ..)

theorem norm_map (g : Slat G → Slat H) (x : Chain G) :
    norm₁ (x.mapDomain g) ≤ norm₁ x := by
  let T := (x.mapDomain g).support
  calc
    _ ≤ ∑ t ∈ T, ∑ s ∈ x.support, |(Finsupp.single (g s) (x s)) t| := by
      apply sum_le_sum
      intro t _
      rw [Finsupp.mapDomain_apply, Finsupp.sum]
      exact abs_sum_le_sum_abs ..
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro s _
      by_cases hg : g s ∈ T
      · rw [sum_eq_single_of_mem (g s) hg, Finsupp.single_eq_same]
        intro t _ ht
        rw [Finsupp.single_apply, ite_eq_right (Ne.symm ht), abs_zero]
      · rw [sum_eq_zero]
        · exact abs_nonneg _
        · intro t ht
          rw [Finsupp.single_apply, ite_eq_right (show g s ≠ t by
            rintro rfl
            contradiction), abs_zero]

private theorem norm_sum {I : Type} (S : Finset I) (f : I → Chain G) :
    norm₁ (∑ i ∈ S, f i) ≤ ∑ i ∈ S, norm₁ (f i) := by
  calc
    _ ≤ ∑ s ∈ (∑ i ∈ S, f i).support, ∑ i ∈ S, |f i s| := by
      apply sum_le_sum
      intro s _
      rw [Finsupp.finsetSum_apply]
      exact abs_sum_le_sum_abs ..
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum (fun i _ => norm_restrict ..)

private theorem norm_one (s : Slat G) : norm₁ (one s) = 1 := by
  simp [norm₁, one]

private theorem norm_bord (s : Slat G) :
    norm₁ (ofIntegral s.bord) + |(s.aug : ℚ)| ≤ (s.len : ℚ) + 1 := by
  induction s with
  | tip a => simp [bord, aug, len, norm₁]
  | add v s ih =>
    rw [bord, map_sub, map_sub, ofIntegral_single, ofIntegral_single,
      ofIntegral_mapDomain, aug, Int.cast_zero, abs_zero, add_zero, Int.cast_one, one_smul,
      len, Nat.cast_add, Nat.cast_one]
    apply (norm_sub ..).trans
    rw [norm_scale, norm_one, mul_one]
    have h := (norm_sub (one s) ((ofIntegral s.bord).mapDomain (add v))).trans
      (add_le_add_right (norm_map (add v) (ofIntegral s.bord)) _)
    rw [norm_one] at h
    apply (add_le_add_left h _).trans
    rw [add_assoc, add_comm ((s.len : ℚ) + 1)]
    exact add_le_add_right ih _

private theorem norm_mass {m : ℕ} {z : Chain G} (h : Mass m z) :
    ∃ n : ℕ, n ≤ m ∧ norm₁ z = (n : ℚ) := by
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨mass x, hx, ?_⟩
  have he : (ofIntegral x).support = x.support := by
    ext t
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, ofIntegral_apply, Int.cast_ne_zero]
  rw [norm₁, he, mass, Nat.cast_sum]
  simp only [ofIntegral_apply, Nat.cast_natAbs, Int.cast_abs]

variable [Group G] [Group H]

/-- Sum the signed faces before collecting. Passing to orbit
representatives and collecting terms never increases the one-norm. -/
theorem boundary_norm {b : Chain H} (hb : b ∈ Graded H (d+1)) :
    norm₁ (bd b) ≤ ((d : ℚ) + 2) * norm₁ b := by
  have he : bd b = ∑ s ∈ b.support, b s • bd (one s) := by
    conv_lhs => rw [expand b, map_sum]
    simp only [map_smul]
  rw [he, mul_comm]
  conv_rhs => rw [norm₁, sum_mul]
  apply (norm_sum ..).trans
  apply sum_le_sum
  intro s hs
  have hl : s.len = d + 1 := ((Finsupp.mem_supported _ _).mp hb hs).1
  rw [norm_scale, bd_one, delta, ofIntegral_mapDomain]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_map ..).trans
  have h := (le_add_of_nonneg_right (abs_nonneg _)).trans (norm_bord s)
  rwa [hl, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] at h

private theorem norm_push {J : G →* H} (hj : Function.Injective J) (z : Chain G) :
    norm₁ (push J z) = norm₁ z := by
  apply le_antisymm (norm_map (Slat.map J) z)
  obtain ⟨r, hr⟩ := hj.exists_leftInverse
  have he : Slat.map r ∘ Slat.map J = id := by
    funext s
    rw [Function.comp_apply, Slat.map_map, hr.id, Slat.map_id, id_eq]
  have h := norm_map (Slat.map r) (z.mapDomain (Slat.map J))
  rwa [← Finsupp.mapDomain_comp, he, Finsupp.mapDomain_id] at h

/-- The exterior boundary has a lower bound independent of any collisions
under `L` or any cancellations in the normalized boundary of `b`. -/
theorem exterior_norm {L J : G →* H} {c : ℤ} {z : Chain G} {b : Chain H}
    (hj : Function.Injective J) (eb : bd b = push L z - (c : ℚ) • push J z) :
    (|(c : ℚ)| - 1) * norm₁ z ≤ norm₁ (bd b) := by
  have e : (c : ℚ) • push J z = push L z - bd b := by rw [eb, sub_sub_cancel]
  rw [sub_mul, one_mul, sub_le_iff_le_add, add_comm]
  calc
    _ = norm₁ ((c : ℚ) • push J z) := by rw [norm_scale, norm_push hj]
    _ = norm₁ (push L z - bd b) := congrArg _ e
    _ ≤ _ := (norm_sub ..).trans (add_le_add_left (norm_map (Slat.map L) z) _)

/-- At fixed integral input budget, a sufficiently large scalar rules
out every nonzero cycle, independently of the group and the field. -/
theorem mass_zero {m : ℕ} {L J : G →* H} {c : ℤ}
    {z : Chain G} {a : Chain (G × G)} {b : Chain H}
    (hj : Function.Injective J) (hc : ((d : ℚ) + 2) * (m : ℚ) < |(c : ℚ)| - 1)
    (h : Witness d L J c z a b) (hm : InputMass m z a b) : z = 0 := by
  obtain ⟨_, _, hb, _, _, eb⟩ := h
  obtain ⟨i, j, k, hk, hz, _, hbm⟩ := hm
  obtain ⟨n, _, hn⟩ := norm_mass hz
  obtain ⟨l, hl, he⟩ := norm_mass hbm
  by_contra hne
  have hp := norm_pos hne
  rw [hn, Nat.cast_pos] at hp
  have hz1 : 1 ≤ norm₁ z := by
    rw [hn, ← Nat.cast_one (R := ℚ)]
    exact Nat.cast_le.mpr hp
  have hb1 : norm₁ b ≤ (m : ℚ) := by
    rw [he]
    exact Nat.cast_le.mpr (by omega)
  have hd : 0 ≤ (d : ℚ) + 2 := add_nonneg (Nat.cast_nonneg _) (by decide)
  have hscalar := (mul_nonneg hd (Nat.cast_nonneg m)).trans hc.le
  exact hc.not_ge ((le_mul_of_one_le_right hscalar hz1).trans
    ((exterior_norm hj eb).trans
      ((boundary_norm hb).trans (mul_le_mul_of_nonneg_left hb1 hd))))

/-- Even a nonzero but closed exterior witness is impossible for a
nonzero input if the scalar has magnitude at least two. -/
theorem closed_zero {L J : G →* H} {c : ℤ} {z : Chain G} {b : Chain H}
    (hj : Function.Injective J) (hc : 2 ≤ c.natAbs)
    (eb : bd b = push L z - (c : ℚ) • push J z) (hb : bd b = 0) : z = 0 := by
  by_contra hn
  have hp : (1 : ℚ) < |(c : ℚ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ← Nat.cast_one (R := ℚ)]
    exact Nat.cast_lt.mpr hc
  have hpos := mul_pos (sub_pos.mpr hp) (norm_pos hn)
  have hnorm := exterior_norm hj eb
  rw [hb, show norm₁ (0 : Chain H) = 0 by simp [norm₁]] at hnorm
  exact hpos.not_ge hnorm

/-- If the scalar is large, every nonzero cycle requires an exterior
witness, in addition to the cycle and primitivity witness. -/
theorem lower_bound {L J : G →* H} {c : ℤ} {z : Chain G} {a : Chain (G × G)} {b : Chain H}
    (hd : 2 ≤ d) (he : Even d) (hj : Function.Injective J) (hc : 2 ≤ c.natAbs)
    (h : Witness d L J c z a b) (hn : z ≠ 0) :
    5 ≤ z.support.card + a.support.card + b.support.card := by
  obtain ⟨hz, ha, _, ec, ea, eb⟩ := h
  have hb : b ≠ 0 := fun he => hn (closed_zero hj hc eb (by rw [he, map_zero]))
  exact Nat.add_le_add (SmallBudget.lower_bound hd he hz ha ec ea hn)
    (card_pos.mpr (Finsupp.support_nonempty_iff.mpr hb))

theorem zero {L J : G →* H} {c : ℤ} {z : Chain G} {a : Chain (G × G)} {b : Chain H}
    (hd : 2 ≤ d) (he : Even d) (hj : Function.Injective J) (hc : 2 ≤ c.natAbs)
    (h : Witness d L J c z a b) (hs : z.support.card + a.support.card + b.support.card ≤ 4) :
    z = 0 := by
  by_contra hn
  have := lower_bound hd he hj hc h hn
  omega

variable [Group K]

theorem filled {L J : G →* H} {c : ℤ} {z : Chain G} {a : Chain (G × G)} {b : Chain H}
    (target : G →* K) (hd : 2 ≤ d) (he : Even d) (hj : Function.Injective J)
    (hc : 2 ≤ c.natAbs) (h : Witness d L J c z a b)
    (hs : z.support.card + a.support.card + b.support.card ≤ 4) :
    Filled d 0 (push target z) := by
  rw [zero hd he hj hc h hs, map_zero]
  exact ⟨0, (Graded ..).zero_mem, map_zero _, by simp⟩

#print axioms norm_pos
#print axioms norm_restrict
#print axioms norm_map
#print axioms boundary_norm
#print axioms exterior_norm
#print axioms mass_zero
#print axioms closed_zero
#print axioms lower_bound
#print axioms zero
#print axioms filled

end SixPoint.Four

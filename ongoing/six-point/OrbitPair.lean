import Orbit
import PrivateFace

/-!
# An exterior pair with one term outside the padded subgroup

If a term is padded, pull it back and add a multiple of its boundary
to the cycle. This leaves its first image with a smaller coefficient.
The other exterior term is held fixed. One of its outside faces has
mass at least its entire inside mass. At every step the part of the
cycle coming from the initial support must therefore lose a slot.
The remaining part stays strictly below the mass of that outside face.
After at most the initial support size many steps the two terms are
both outside, where the private-face estimate applies.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.Elimination SixPoint.Four SixPoint.Diagonal
open scoped Classical
open Finset

namespace WeightProof.OrbitPair

variable {G H : Type} [Group G] [Group H] {d : ℕ}
  {L J : G →* H} {c : ℤ} {z : Chain G} {b : Chain H}

def price (d m : ℕ) := 2*m + (m + m*(d+2))*Degenerate.price d

private def gap (J : G →* H) (w : Chain H) (q : ℚ) : Prop :=
  (∃ t ∉ Set.range (Slat.map J), q ≤ |w t|) ∧
  ∀ T : Finset (Slat G), (∑ s ∈ T, |w (s.map J)|) ≤ q

private theorem inj (hj : Function.Injective J) : Function.Injective (Slat.map J) := by
  obtain ⟨r, hr⟩ := hj.exists_leftInverse
  refine Function.LeftInverse.injective (g := Slat.map r) fun v => ?_
  rw [Slat.map_map, hr.id, Slat.map_id]

private theorem large (hc : 2 ≤ c.natAbs) : (2 : ℚ) ≤ |(c : ℚ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast hc

private theorem force (hd : 4 ≤ d) (he : Even d) (hj : Function.Injective J)
    (t : Slat H) (ht : t.len = d+1) (hh : t.head = 1)
    (hn : ¬ ∀ x ∈ entries t, x ∈ J.range) (ne : bd (one t) ≠ 0) (β : ℚ) :
    gap J (β • bd (one t)) |β| := by
  let R := Set.range (Slat.map J)
  have uniqueness (u v) (hu : u ∈ (bd (one t)).support) (hv : v ∈ (bd (one t)).support)
      (hu' : u ∈ R) (hv' : v ∈ R) : u = v := by
    have mem (s) (h : s ∈ R) : ∀ x ∈ entries s, x ∈ J.range := by
      obtain ⟨a, rfl⟩ := h
      rw [entries_map]
      intro x hx
      obtain ⟨y, _, rfl⟩ := mem_image.mp hx
      exact ⟨_,rfl⟩
    exact PureFace.unique (by omega : 2 ≤ d) J.range t ht hh hn u v hu hv
      (mem u hu') (mem v hv')
  constructor
  · have hy : bd (one t) ∈ Cycle H d := boundary_le ⟨one t, Finsupp.single_mem_supported _ _
      (show t.len = d+1 ∧ t.head = 1 from ⟨ht,hh⟩), rfl⟩
    have two := SmallBudget.cycle_support (by omega) he hy.1 hy.2 ne
    have ex : ∃ v ∈ (bd (one t)).support, v ∉ R := by
      by_contra! h
      have := card_le_one.mpr (fun x hx y hy => uniqueness x y hx hy (h x hx) (h y hy))
      omega
    obtain ⟨v,hv,hv'⟩ := ex
    refine ⟨v,hv',?_⟩
    have hv'' := Finsupp.mem_support_iff.mp hv
    rw [bd_one, ofIntegral_apply, Int.cast_ne_zero] at hv''
    rw [Finsupp.smul_apply, smul_eq_mul, abs_mul, bd_one, ofIntegral_apply, ← Int.cast_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast Int.one_le_abs hv'')
  intro T
  by_cases h : ∃ s ∈ T, bd (one t) (s.map J) ≠ 0
  · obtain ⟨s, hs, hne⟩ := h
    rw [sum_eq_single_of_mem s hs, Finsupp.smul_apply, smul_eq_mul, abs_mul]
    · exact mul_le_of_le_one_right (abs_nonneg _) (OddFace.bound he t ht _)
    intro v _ hv
    have h0 : bd (one t) (v.map J) = 0 := by
      by_contra h'
      exact hv (inj hj (uniqueness _ _ (Finsupp.mem_support_iff.mpr h')
        (Finsupp.mem_support_iff.mpr hne) ⟨v,rfl⟩ ⟨s,rfl⟩))
    rw [Finsupp.smul_apply, h0, smul_zero, abs_zero]
  push Not at h
  rw [sum_eq_zero (fun s hs => by rw [Finsupp.smul_apply, h s hs, smul_zero, abs_zero])]
  exact abs_nonneg _

private theorem descend {w : Chain H} {x y : Chain G} {q : ℚ}
    (hj : Function.Injective J) (hc : 2 ≤ c.natAbs)
    (hg : gap J w q) (hx : norm₁ (z - x) < q)
    (ey : push L z = (c : ℚ) • push J y + w) :
    ∃ x' : Chain G, x'.support.card < x.support.card ∧ norm₁ (y - x') < q := by
  obtain ⟨t, ht, ht'⟩ := hg.1
  have outside : push L x t ≠ 0 := by
    intro h
    have e : push L (z-x) t = w t := by
      have ez : push J y t = 0 := Finsupp.mapDomain_of_notMem_range _ _ ht
      rw [map_sub, Finsupp.sub_apply, h, sub_zero, ey, Finsupp.add_apply, Finsupp.smul_apply,
        ez, smul_zero, zero_add]
    have hn := (norm_restrict (push L (z-x)) {t}).trans (norm_map (Slat.map L) (z-x))
    rw [sum_singleton, e] at hn
    exact hx.not_ge (ht'.trans hn)
  let R (u : Slat H) := u ∈ Set.range (Slat.map J)
  let p := (push L x).filter R
  have cp : p.support.card < x.support.card := by
    rw [show p = _ from rfl, Finsupp.support_filter]
    refine lt_of_lt_of_le (card_lt_card (filter_ssubset.mpr
      ⟨t, Finsupp.mem_support_iff.mpr outside, ht⟩)) (Cone.map_bound (Slat.map L) _)
  obtain ⟨r, hr⟩ := hj.exists_leftInverse
  have ep : push J (send r p) = p := by
    rw [expand p]
    simp only [map_sum, map_smul, send_one, push_one]
    apply sum_congr rfl
    intro u hu
    rw [show p = _ from rfl, Finsupp.support_filter] at hu
    obtain ⟨v, rfl⟩ := (mem_filter.mp hu).2
    rw [Slat.map_map v J r, hr.id, Slat.map_id]
  have cn : (c : ℚ) ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by decide) (large hc))
  let a := (c : ℚ)⁻¹ • send r p
  have ca : a.support.card < x.support.card :=
    lt_of_le_of_lt ((card_le_card Finsupp.support_smul).trans (Cone.map_bound (Slat.map r) _)) cp
  refine ⟨a, ca, ?_⟩
  have eq (s : Slat G) : ((c : ℚ) • (y - a)) s = push L (z - x) (s.map J) - w (s.map J) := by
    have e1 : push J y (s.map J) = y s := Finsupp.mapDomain_apply_of_injective (inj hj) y s
    have e2 : send r p s = push L x (s.map J) := by
      have e : push J (send r p) (s.map J) = send r p s :=
        Finsupp.mapDomain_apply_of_injective (inj hj) (send r p) s
      rw [ep] at e
      exact e.symm.trans (Finsupp.filter_apply_pos _ _ (show R (s.map J) from ⟨s,rfl⟩))
    unfold a
    rw [smul_sub, smul_inv_smul₀ cn, Finsupp.sub_apply, e2, map_sub, Finsupp.sub_apply, ey,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, e1]
    abel
  let T := ((c : ℚ) • (y - a)).support
  have h : |(c : ℚ)| * norm₁ (y - a) ≤ norm₁ (z-x) + q := by
    rw [← Orbit.scale hc]
    calc
      _ ≤ ∑ s ∈ T, (|push L (z-x) (s.map J)| + |w (s.map J)|) :=
        sum_le_sum fun s _ => by rw [eq]; exact abs_sub ..
      _ ≤ _ := by
        have hi := norm_restrict (push L (z-x)) (T.image (Slat.map J))
        rw [sum_image (inj hj).injOn] at hi
        rw [sum_add_distrib]
        exact add_le_add (hi.trans (norm_map (Slat.map L) _)) (hg.2 T)
  have hq : 0 ≤ norm₁ (y - a) := sum_nonneg fun _ _ => abs_nonneg _
  have := mul_le_mul_of_nonneg_right (large hc) hq
  linarith

private theorem iterate (hd : 4 ≤ d) (he : Even d) (hj : Function.Injective J)
    (hc : 2 ≤ c.natAbs) (t : Slat H) (ht : one t ∈ Graded H (d+1))
    (hm : ¬ ∀ u ∈ entries t, u ∈ J.range) (β : ℚ) (hg : gap J (β • bd (one t)) |β|)
    (n : ℕ) (s : Slat H) (hs : s.len = d+1 ∧ s.head = 1) (α : ℚ)
    (hz : z ∈ Cycle G d) (eb : α • bd (one s) + β • bd (one t) =
      push L z - (c : ℚ) • push J z)
    (x : Chain G) (hx : norm₁ (z - x) < |β|) (cn : x.support.card ≤ n) :
    Filled d (n + (z.support.card + n*(d+2))*Degenerate.price d) z := by
  induction n using Nat.strong_induction_on generalizing z s α x with
  | h n ih =>
    by_cases h : ∀ u ∈ entries s, u ∈ J.range
    · obtain ⟨r, hr⟩ := hj.exists_leftInverse
      let v := s.map r
      have ev : v.map J = s := Orbit.retract r hr s h
      have hv : v.len = d+1 ∧ v.head = 1 := by
        refine ⟨(len_map s r).trans hs.1, hr.injective ?_⟩
        rw [← head_map v J, ev, hs.2, map_one]
      let a := (c : ℚ)⁻¹ * α
      let u := a • one v
      have hu : u ∈ Graded G (d+1) :=
        (Graded ..).smul_mem _ (Finsupp.single_mem_supported _ _ hv)
      have cu : u.support.card ≤ 1 :=
        (card_le_card Finsupp.support_smul).trans (Cone.one_bound v)
      let y := z + bd u
      have hy : y ∈ Cycle G d := (Cycle G d).add_mem hz (boundary_le ⟨_,hu,rfl⟩)
      have cy : y.support.card ≤ z.support.card + (d+2) := by
        have hbd : (bd u).support.card ≤ d+2 := by
          rw [bd_eq]
          exact (Cone.map_bound core _).trans ((Cone.raw_bound (graded_le hu)).trans
            (by simpa only [one_mul] using Nat.mul_le_mul_right (d+2) cu))
        exact (card_le_card Finsupp.support_add).trans ((card_union_le ..).trans
          (Nat.add_le_add (le_refl _) hbd))
      have nc : (c : ℚ) ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by decide) (large hc))
      have eq : (c : ℚ) • push J (bd u) = α • bd (one s) := by
        unfold u a
        rw [← bd_push, map_smul, push_one, ev, map_smul, ← mul_smul, ← mul_assoc,
          mul_inv_cancel₀ nc, one_mul]
      have ey : push L z = (c : ℚ) • push J y + β • bd (one t) := by
        unfold y
        rw [map_add, smul_add, eq, add_assoc, eb]
        abel
      obtain ⟨x',cx',hx'⟩ := descend hj hc hg hx ey
      have eb' : a • bd (one (v.map L)) + β • bd (one t) =
          push L y - (c : ℚ) • push J y := by
        have el : push L (bd u) = a • bd (one (v.map L)) := by
          unfold u
          rw [← bd_push, map_smul, push_one, map_smul]
        conv_rhs => lhs; rw [show y = z + bd u from rfl, map_add, el, ey]
        abel
      have h' : (v.map L).len = d+1 ∧ (v.map L).head = 1 :=
        ⟨(len_map ..).trans hv.1, by rw [head_map, hv.2, map_one]⟩
      obtain ⟨p,hp,ep,cp⟩ := ih _ (lt_of_lt_of_le cx' cn) _ h' a hy eb' x' hx' le_rfl
      refine ⟨p-u, (Graded ..).sub_mem hp hu, ?_, ?_⟩
      · rw [map_sub, ep, show y = z + bd u from rfl, add_sub_cancel_right]
      have hstep : x'.support.card + 1 ≤ n := lt_of_lt_of_le cx' cn
      have hmul := Nat.mul_le_mul_right (d+2) hstep
      rw [Nat.add_mul, one_mul] at hmul
      have hrest := Nat.mul_le_mul_right (Degenerate.price d) (show
        y.support.card + x'.support.card*(d+2) ≤ z.support.card + n*(d+2) by omega)
      exact (Cone.sub_bound _ _).trans (by omega)
    let B := α • one s + β • one t
    have hB : B ∈ Graded H (d+1) :=
      (Graded ..).add_mem ((Graded ..).smul_mem _ (Finsupp.single_mem_supported _ _ hs))
        ((Graded ..).smul_mem _ ht)
    have eB : bd B = push L z - (c : ℚ) • push J z := by
      unfold B
      rw [map_add, map_smul, map_smul, eb]
    have sub : B.support ⊆ {s,t} := Finsupp.support_add.trans
      (union_subset (Finsupp.support_smul.trans (Finsupp.support_single_subset.trans
        (singleton_subset_iff.mpr (mem_insert_self ..))))
        (Finsupp.support_smul.trans (Finsupp.support_single_subset.trans
          (singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self t))))))
    have bound := (card_le_card sub).trans card_le_two
    have out (u) (hu : u ∈ B.support) : ¬ ∀ v ∈ entries u, v ∈ J.range := by
      rcases mem_insert.mp (sub hu) with rfl | e
      · exact h
      rwa [mem_singleton.mp e]
    obtain ⟨p,hp,ep,cp⟩ := Degenerate.fill hz (PrivateFace.mixed hd he hj hc hB eB out (by omega))
    exact ⟨p,hp,ep,cp.trans (le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))⟩

/-- Two terms, at least one of which is not supported in the padded
subgroup. Coefficients and matrix ranks play no role in the cost. -/
theorem pair (hd : 4 ≤ d) (he : Even d) (hj : Function.Injective J)
    (hc : 2 ≤ c.natAbs) (hz : z ∈ Cycle G d) (hb : b ∈ Graded H (d+1))
    (eb : bd b = push L z - (c : ℚ) • push J z) (hs : b.support.card ≤ 2)
    (hm : ∃ t ∈ b.support, ¬ ∀ x ∈ entries t, x ∈ J.range) :
    Filled d (price d z.support.card) z := by
  have short {v : Chain H} (hv : v ∈ Graded H (d+1))
      (ev : bd v = push L z - (c : ℚ) • push J z) (cv : v.support.card ≤ 1) :
      Filled d (price d z.support.card) z := by
    obtain ⟨p,hp,ep,cp⟩ := Orbit.single (by omega) he hj hc hv ev cv
    exact ⟨p,hp,ep,cp.trans (Nat.le_add_right ..)⟩
  by_cases sm : b.support.card ≤ 1
  · exact short hb eb sm
  obtain ⟨t, ht, hm⟩ := hm
  obtain ⟨s, hs⟩ := card_eq_one.mp (show (b.support.erase t).card = 1 by
    rw [card_erase_of_mem ht]; omega)
  have st : s ∈ b.support := mem_of_mem_erase (hs.symm ▸ mem_singleton_self s)
  have gs : s.len = d+1 ∧ s.head = 1 := (Finsupp.mem_supported _ _).mp hb st
  have gt : t.len = d+1 ∧ t.head = 1 := (Finsupp.mem_supported _ _).mp hb ht
  have e : b = b s • one s + b t • one t := by
    conv_lhs => rw [expand b, ← sum_erase_add _ _ ht, hs, sum_singleton]
  have e' := (congrArg bd e.symm).trans eb
  rw [map_add, map_smul, map_smul] at e'
  by_cases hn : bd (one t) = 0
  · rw [hn, smul_zero, add_zero, ← map_smul] at e'
    exact short ((Graded ..).smul_mem _ (Finsupp.single_mem_supported _ _ gs)) e'
      ((card_le_card Finsupp.support_smul).trans (Cone.one_bound _))
  have hg := force hd he hj t gt.1 gt.2 hm hn (b t)
  have hx : norm₁ (z - z) < |b t| := by
    simpa [norm₁] using (abs_pos.mpr (Finsupp.mem_support_iff.mp ht))
  obtain ⟨p,hp,ep,cp⟩ := iterate hd he hj hc t (Finsupp.single_mem_supported _ _ gt)
    hm (b t) hg z.support.card s gs (b s) hz e' z hx le_rfl
  exact ⟨p,hp,ep,cp.trans (Nat.add_le_add (by omega) le_rfl)⟩

#print axioms pair

end WeightProof.OrbitPair

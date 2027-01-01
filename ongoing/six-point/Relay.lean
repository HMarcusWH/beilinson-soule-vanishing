import Relabel
import Four
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Relabelling with several states

Different relabellings of the same exterior witness may pass parts of
their boundary to one another. Strict dominance in one direction gives a
spanning family by the maximum principle. Only an independent subfamily
is needed for the filling, so the cost depends on the number of distinct
output simplices, regardless of the number of states.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.Elimination Finset
open scoped Classical

namespace WeightProof.Relay

variable {G H I : Type} [Group G] [Group H] [Fintype I] {d M : ℕ}
  {L J : G →* H} {c : ℤ} {z : Chain G} {b : Chain H}

/-- One fixed side spans the target. Each opposite side is a signed
combination of these states with strictly smaller total absolute weight. -/
def Dominates (p q : ℚ) (x y : I → Chain G) (z : Chain G) : Prop :=
  z ∈ Submodule.span ℚ (Set.range x) ∧ ∀ i, ∃ a : I → ℚ,
    (∑ j, |a j|) < |p| ∧ q • y i = ∑ j, a j • x j

/-- Each state independently relabels every exterior simplex, respecting
the shared face identifications. The two outputs are computed on the
given cycle. Either direction of dominance works, including at zero. -/
def Test (M : ℕ) (L J : G →* H) (c : ℤ) (z : Chain G) (b : Chain H) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (r : I → Slat H → H → G) (f : I → Slat H → Slat G),
    (∀ i, ∀ s ∈ b.support, ∀ t ∈ (raw (one s)).support,
      (t.map (r i s)).core = f i t.core) ∧
    let x := fun i => Finsupp.lmapDomain ℚ ℚ (f i) (push L z)
    let y := fun i => Finsupp.lmapDomain ℚ ℚ (f i) (push J z)
    (∃ T : Finset (Slat G), T.card ≤ M ∧
      ∀ i, (x i - (c : ℚ) • y i).support ⊆ T) ∧
    (Dominates 1 c x y z ∨ Dominates c 1 y x z)

omit [Group G] in
private theorem span {x y : I → Chain G} {p q : ℚ}
    (h : Dominates p q x y z)
    (S : Submodule ℚ (Chain G)) (hs : ∀ i, p • x i - q • y i ∈ S) :
    z ∈ S := by
  by_contra hn
  obtain ⟨f, hf, hS⟩ := Submodule.exists_le_ker_of_notMem hn
  have nonzero : ∃ i, f (x i) ≠ 0 := by
    by_contra! hzero
    have le : Submodule.span ℚ (Set.range x) ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hzero i
    exact hf (le h.1)
  obtain ⟨j, hj⟩ := nonzero
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => |f (x i)|) ⟨j, mem_univ _⟩
  have hp := lt_of_lt_of_le (abs_pos.mpr hj) (hi j (mem_univ _))
  obtain ⟨a, ha, he⟩ := h.2 i
  have e : f (p • x i - q • y i) = 0 := hS (hs i)
  rw [he, map_sub, map_smul, map_sum, smul_eq_mul, sub_eq_zero] at e
  have bad : |p| * |f (x i)| < |p| * |f (x i)| := calc
    _ = |∑ k, f (a k • x k)| := by rw [← abs_mul, e]
    _ ≤ ∑ k, |f (a k • x k)| := abs_sum_le_sum_abs ..
    _ ≤ (∑ k, |a k|) * |f (x i)| := by
      rw [sum_mul]
      apply sum_le_sum
      intro k hk
      rw [map_smul, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hi k hk) (abs_nonneg _)
    _ < _ := mul_lt_mul_of_pos_right ha hp
  exact lt_irrefl _ bad

omit [Group G] in
private theorem count (v : I → Chain G) (h : LinearIndependent ℚ v)
    (T : Finset (Slat G)) (ht : ∀ i, (v i).support ⊆ T) :
    Fintype.card I ≤ T.card := by
  let w (i : I) (j : T) := v i j.val
  have hw : LinearIndependent ℚ w := by
    apply linearIndependent_iff'.mpr
    intro D f hf
    apply (linearIndependent_iff'.mp h) D f
    ext j
    rw [Finsupp.zero_apply]
    by_cases hj : j ∈ T
    · have e := congrFun hf ⟨j, hj⟩
      simpa only [w, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Finsupp.finsetSum_apply,
        Finsupp.smul_apply] using e
    rw [Finsupp.finsetSum_apply]
    apply sum_eq_zero
    intro i _
    rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp
      (show j ∉ (v i).support from fun e => hj (ht i e)), smul_zero]
  simpa only [Module.finrank_pi, Fintype.card_coe] using hw.fintype_card_le_finrank

/-- Compress an arbitrary finite collection of witnesses by selecting a
basis of their boundaries. The support bound only counts boundary slots. -/
theorem compress (w : I → Chain G) (B : ℕ) (hw : ∀ i, w i ∈ Graded G (d+1))
    (cw : ∀ i, (w i).support.card ≤ B) (T : Finset (Slat G))
    (ht : ∀ i, (bd (w i)).support ⊆ T)
    (hz : z ∈ Submodule.span ℚ (Set.range (fun i => bd (w i)))) :
    Filled d (T.card * B) z := by
  obtain ⟨K, a, ia, he, hi⟩ := exists_linearIndependent' ℚ (fun i => bd (w i))
  let : Fintype K := Fintype.ofInjective a ia
  have hc := count _ hi T (fun k => ht (a k))
  rw [← he] at hz
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hz
  refine ⟨∑ k, u k • w (a k), (Graded ..).sum_mem fun k _ =>
    (Graded ..).smul_mem _ (hw (a k)), ?_, ?_⟩
  · simpa only [map_sum, map_smul, Function.comp_apply] using hu
  refine (Cone.sum_bound _ _ B (fun k _ =>
    (card_le_card Finsupp.support_smul).trans (cw (a k)))).trans ?_
  rw [card_univ]
  exact Nat.mul_le_mul_right _ hc

/-- A special case uses only transitions between individual states.
One state recovers every input tuple along J. For every state the
L-output on these tuples agrees with the J-output of a successor.
The number of states need not be bounded by M. -/
theorem transitions (hc : 2 ≤ c.natAbs) (T : Finset (Slat G)) (hT : T.card ≤ M)
    (r : I → Slat H → H → G) (f : I → Slat H → Slat G)
    (hf : ∀ i, ∀ s ∈ b.support, ∀ t ∈ (raw (one s)).support,
      (t.map (r i s)).core = f i t.core)
    (hs : ∀ i, ∀ s ∈ z.support, f i (s.map J) ∈ T)
    (start : ∃ i, ∀ s ∈ z.support, f i (s.map J) = s)
    (step : ∀ i, ∃ j, ∀ s ∈ z.support, f i (s.map L) = f j (s.map J)) :
    Test M L J c z b := by
  let x := fun i => Finsupp.lmapDomain ℚ ℚ (f i) (push L z)
  let y := fun i => Finsupp.lmapDomain ℚ ℚ (f i) (push J z)
  have out (i) (p : G →* H) : Finsupp.lmapDomain ℚ ℚ (f i) (push p z) =
      ∑ s ∈ z.support, z s • one (f i (s.map p)) := by
    conv_lhs => rw [expand z]
    simp only [map_sum, map_smul, push_one]
    apply sum_congr rfl
    intro s _
    rw [show Finsupp.lmapDomain ℚ ℚ (f i) (one (s.map p)) = one (f i (s.map p))
      from Finsupp.mapDomain_single]
  have nextState (i) : ∃ j, x i = y j := by
    obtain ⟨j, hj⟩ := step i
    refine ⟨j, ?_⟩
    unfold x y
    rw [out, out]
    exact sum_congr rfl fun s h => by rw [hj s h]
  have sy (i) : (y i).support ⊆ T := by
    have hh : y i ∈ Finsupp.supported ℚ ℚ (T : Set (Slat G)) := by
      unfold y
      rw [out]
      exact Submodule.sum_mem _ fun s h =>
        Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ (hs i s h))
    exact (Finsupp.mem_supported _ _).mp hh
  refine ⟨I, inferInstance, r, f, hf, ⟨T, hT, ?_⟩, Or.inr ⟨?_, ?_⟩⟩
  · intro i
    obtain ⟨j, hj⟩ := nextState i
    change (x i - (c : ℚ) • y i).support ⊆ T
    rw [hj]
    exact Finsupp.support_sub.trans (union_subset (sy j) (Finsupp.support_smul.trans (sy i)))
  · obtain ⟨i, hi⟩ := start
    apply Submodule.subset_span
    refine ⟨i, ?_⟩
    refine (out i J).trans (Eq.trans ?_ (expand z).symm)
    exact sum_congr rfl fun s h => by rw [hi s h]
  intro i
  obtain ⟨j, hj⟩ := nextState i
  refine ⟨fun k => if k = j then 1 else 0, ?_, ?_⟩
  · have hlarge : (1 : ℚ) < |(c : ℚ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ← Nat.cast_one (R := ℚ)]
      exact Nat.cast_lt.mpr hc
    simpa [abs_ite] using hlarge
  · change (1 : ℚ) • x i = ∑ k, (if k = j then (1 : ℚ) else 0) • y k
    simp [hj, ite_smul]

/-- All input sizes are allowed. The filling stays in the original group. -/
theorem fill (hb : b ∈ Graded H (d+1))
    (eb : bd b = push L z - (c : ℚ) • push J z) (ht : Test M L J c z b) :
    Filled d (M * b.support.card) z := by
  obtain ⟨I, fi, r, f, hf, ⟨T, hT, hs⟩, h⟩ := ht
  choose w hw cw ew using fun i => Relabel.relabel hb (r i) (f i) (hf i)
  let x := fun i => Finsupp.lmapDomain ℚ ℚ (f i) (push L z)
  let y := fun i => Finsupp.lmapDomain ℚ ℚ (f i) (push J z)
  have he (i) : bd (w i) = x i - (c : ℚ) • y i := by
    rw [ew, eb, map_sub, map_smul]
  let S := Submodule.span ℚ (Set.range (fun i => bd (w i)))
  have mem (i) : x i - (c : ℚ) • y i ∈ S := by
    rw [← he]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hz : z ∈ S := by
    rcases h with h | h
    · apply span h
      intro i
      rw [one_smul]
      exact mem i
    apply span h
    intro i
    rw [one_smul, ← neg_sub]
    exact S.neg_mem (mem i)
  obtain ⟨v, hv, e, k⟩ := compress w _ hw cw T (fun i => by rw [he]; exact hs i) hz
  exact ⟨v, hv, e, k.trans (Nat.mul_le_mul_right _ hT)⟩

#print axioms compress
#print axioms transitions
#print axioms fill

end WeightProof.Relay

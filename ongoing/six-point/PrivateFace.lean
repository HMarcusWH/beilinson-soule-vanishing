import PureFace
import OddFace
import FaceCount
import Four

/-!
# Detecting padded boundary terms by a private face

In the exterior equation, the mass on distinct tuples in the padded
subgroup must exceed the mass on distinct tuples outside it, unless
the input has no distinct tuple at all. But every outside tuple has at
most one face in the subgroup, with coefficient of magnitude at most
one when that face is distinct. Thus the equation cannot hold if
each distinct padded tuple has a distinct face detecting it alone.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Four
open scoped Classical
open Finset

namespace WeightProof.PrivateFace

variable {G H : Type} [Group G] [Group H] {d : ℕ}
  {L J : G →* H} {c : ℤ} {z : Chain G} {b : Chain H}

def Inside (U : Subgroup H) (s : Slat H) : Prop :=
  ∀ x ∈ entries s, x ∈ U

/-- All surviving boundary terms supported inside the padded subgroup. -/
def part (J : G →* H) (b : Chain H) : Finset (Slat H) :=
  (bd b).support.filter (Inside J.range)

/-- Each distinct tuple inside has a face with at least d vertices
which occurs on no other term inside. Repeated terms count as possible
competitors. The number of competitors need not be bounded. -/
def Isolated (d : ℕ) (J : G →* H) (b : Chain H) : Prop :=
  ∀ s ∈ part J b, d < (entries s).card → ∃ t,
    Inside J.range t ∧ d ≤ (entries t).card ∧ bd (one s) t ≠ 0 ∧
      ∀ v ∈ part J b, bd (one v) t ≠ 0 → v = s

private theorem find {s : Slat H} (hd : 4 ≤ d) (he : Even d)
    (hb : b ∈ Graded H (d+1)) (hs : s ∈ part J b)
    (hi : d < (entries s).card) (hc : 3 * (part J b).card < d+3) :
    ∃ t, Inside J.range t ∧ d ≤ (entries t).card ∧ bd (one s) t ≠ 0 ∧
      ∀ v ∈ part J b, bd (one v) t ≠ 0 → v = s := by
  have grad : bd b ∈ Cycle H d := boundary_le ⟨_, hb, rfl⟩
  have hg (v : Slat H) (hv : v ∈ part J b) : v.len = d ∧ v.head = 1 :=
    (Finsupp.mem_supported _ _).mp grad.1 (mem_filter.mp hv).1
  let R := (part J b).erase s
  have h (v : Slat H) (hv : v ∈ R) :
      ∃ E : Finset (Slat H), E.card ≤ 2 ∧ ∀ u, s.Touches u → v.Touches u → u ∈ E := by
    obtain ⟨hne, hv'⟩ := mem_erase.mp hv
    exact FaceCount.shared ((hg s hs).1.trans (hg v hv').1.symm) hne.symm
  choose! E hE he' using h
  let L := R.image fun v => (FaceCount.front v).core
  let F := R.biUnion E
  have few : F.card ≤ R.card * 2 := card_biUnion_le_card_mul _ _ _ hE
  have hL : L.card ≤ R.card := card_image_le
  have ex : ¬ (raw (one s)).support ⊆ insert (FaceCount.front s) (L ∪ F) := by
    intro hsub
    have hc' := (card_le_card hsub).trans (card_insert_le _ _)
    have c := card_union_le L F
    have hs' := (FaceCount.raw_distinct s).2 ((hg s hs).1.trans_lt hi)
      (by rw [(hg s hs).1]; omega)
    rw [(hg s hs).1] at hs'
    have hR : R.card = (part J b).card - 1 := card_erase_of_mem hs
    omega
  obtain ⟨t, ht, hn⟩ := not_subset.mp ex
  simp only [mem_insert, mem_union, not_or] at hn
  have ht' := FaceCount.meets ht
  have hh : t.head = 1 := by
    have e := (hg s hs).2
    cases ht' with
    | first => exact (hn.1 rfl).elim
    | second | later => exact e
  refine ⟨t, ?_, ?_, OddFace.even he s (hg s hs).1 (hg s hs).2 hi t hh
    (Finsupp.mem_support_iff.mp ht), ?_⟩
  · intro x hx
    exact (mem_filter.mp hs).2 x (mem_entries.mpr (vertex_up ht' (mem_entries.mp hx)))
  · obtain ⟨a, ha⟩ := missing ht'
    have sub : entries s ⊆ insert a (entries t) := fun x hx =>
      mem_insert.mpr ((ha x (mem_entries.mp hx)).imp_right mem_entries.mpr)
    have := (card_le_card sub).trans (card_insert_le _ _)
    omega
  intro v hv hn'
  by_contra hv'
  have hr : v ∈ R := mem_erase.mpr ⟨hv', hv⟩
  rw [FaceCount.ordinary (show 2 ≤ v.len by rw [(hg v hv).1]; omega)
    (hg v hv).2 hh (fun e => hn.2.1 (mem_image.mpr ⟨v, hr, e.symm⟩))] at hn'
  exact hn.2.2 (mem_biUnion.mpr ⟨v, hr, he' v hr t ht'
    (FaceCount.meets (Finsupp.mem_support_iff.mpr hn'))⟩)

private def outer (U : Subgroup H) (d : ℕ) (y : Chain H) : Finset (Slat H) :=
  y.support.filter fun v => ¬ Inside U v ∧ d < (entries v).card

private def inner (J : G →* H) (d : ℕ) (b : Chain H) : Finset (Slat H) :=
  (part J b).filter fun s => d < (entries s).card

private theorem floor {s t : Slat H} (hn : bd (one s) t ≠ 0) : 1 ≤ |bd (one s) t| := by
  rw [bd_one, ofIntegral_apply, Int.cast_ne_zero] at hn
  rw [bd_one, ofIntegral_apply, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hn

private theorem drain {s t : Slat H} (hd : 4 ≤ d) (hb : b ∈ Graded H (d+1))
    (hs : s ∈ part J b) (ht : Inside J.range t) (hi : d ≤ (entries t).card)
    (hn : bd (one s) t ≠ 0) (hu : ∀ v ∈ part J b, bd (one v) t ≠ 0 → v = s) :
    |bd b s| ≤ ∑ v ∈ outer J.range d (bd b),
      if bd (one v) t ≠ 0 then |bd b v| else 0 := by
  let y := bd b
  let f (v : Slat H) := y v * bd (one v) t
  have hy : y ∈ Cycle H d := boundary_le ⟨_, hb, rfl⟩
  have total : ∑ v ∈ y.support, f v = 0 := by
    have e : bd y = 0 := hy.2
    rw [expand y, map_sum] at e
    simpa only [f, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.zero_apply] using DFunLike.congr_fun e t
  have hot (v) (hv : v ∈ y.support) (hv' : v ≠ s) (h : bd (one v) t ≠ 0) :
      v ∈ outer J.range d y ∧ |bd (one v) t| ≤ 1 := by
    have hout : ¬ Inside J.range v := fun h' => hv' (hu v (mem_filter.mpr ⟨hv,h'⟩) h)
    have hg : v.len = d ∧ v.head = 1 := (Finsupp.mem_supported _ _).mp hy.1 hv
    have e := PureFace.high (by omega : 3 ≤ d) J.range v hg.1 hg.2 hout t
      (Finsupp.mem_support_iff.mpr h) ht hi
    exact ⟨mem_filter.mpr ⟨hv, hout, e.1⟩, e.2⟩
  have sub : outer J.range d y ⊆ y.support.erase s := by
    intro v hv
    obtain ⟨hv, h, _⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨fun e => h (e.symm ▸ (mem_filter.mp hs).2), hv⟩
  have eq : ∑ v ∈ outer J.range d y, f v = -f s := by
    rw [sum_subset sub, sum_erase_eq_sub (mem_filter.mp hs).1, total, zero_sub]
    intro v hv h
    obtain ⟨hne, hv⟩ := mem_erase.mp hv
    have he : bd (one v) t = 0 := by_contra fun h' => h (hot v hv hne h').1
    unfold f
    rw [he, mul_zero]
  calc
    _ ≤ |f s| := by
      rw [show f s = _ from rfl, abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) (floor hn)
    _ = |∑ v ∈ outer J.range d y, f v| := by rw [eq, abs_neg]
    _ ≤ ∑ v ∈ outer J.range d y, |f v| := abs_sum_le_sum_abs ..
    _ ≤ _ := by
      apply sum_le_sum
      intro v hv
      unfold f
      split
      · rename_i h
        obtain ⟨hne,hv⟩ := mem_erase.mp (sub hv)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hot v hv hne h).2
      · rename_i h
        rw [not_ne_iff.mp h, mul_zero, abs_zero]

private theorem compare (hd : 4 ≤ d) (hb : b ∈ Graded H (d+1)) (h : Isolated d J b) :
    (∑ s ∈ inner J d b, |bd b s|) ≤ ∑ v ∈ outer J.range d (bd b), |bd b v| := by
  let I := inner J d b
  let O := outer J.range d (bd b)
  have ex (s) (hs : s ∈ I) := h s (mem_filter.mp hs).1 (mem_filter.mp hs).2
  choose! f hf hf' hn hu using ex
  calc
    _ ≤ ∑ s ∈ I, ∑ v ∈ O, if bd (one v) (f s) ≠ 0 then |bd b v| else 0 :=
      sum_le_sum fun s hs => drain hd hb (mem_filter.mp hs).1
        (hf s hs) (hf' s hs) (hn s hs) (hu s hs)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro v hv
      have hy : bd b ∈ Cycle H d := boundary_le ⟨_, hb, rfl⟩
      obtain ⟨hv, hv', _⟩ := mem_filter.mp hv
      have hg : v.len = d ∧ v.head = 1 := (Finsupp.mem_supported _ _).mp hy.1 hv
      by_cases h : ∃ s ∈ I, bd (one v) (f s) ≠ 0
      · obtain ⟨s, hs, hne⟩ := h
        rw [sum_eq_single_of_mem s hs, ite_eq_left hne]
        intro t ht hts
        refine ite_eq_right fun ht' => hts ?_
        have eq := PureFace.unique (by omega : 2 ≤ d-1) J.range v (by omega) hg.2 hv'
          (f t) (f s) (Finsupp.mem_support_iff.mpr ht') (Finsupp.mem_support_iff.mpr hne)
          (hf t ht) (hf s hs)
        exact hu s hs t (mem_filter.mp ht).1 (eq ▸ hn t ht)
      rw [sum_eq_zero (fun s hs => ite_eq_right (fun e => h ⟨s, hs, e⟩))]
      exact abs_nonneg _

private theorem high {t : Slat H} (hi : d < (entries t).card) :
    push L (z.filter (fun s => d < (entries s).card)) t = push L z t := by
  let P (s : Slat G) := d < (entries s).card
  let x := z.filter P
  let y := z.filter (fun s => ¬ P s)
  have ez : x + y = z := Finsupp.filter_add_filter_not z P
  have zero : push L y t = 0 := by
    by_contra hn
    have e : t ∈ (y.mapDomain (Slat.map L)).support := Finsupp.mem_support_iff.mpr hn
    obtain ⟨v, hv, rfl⟩ := mem_image.mp (Finsupp.mapDomain_support e)
    rw [show y = _ from rfl, Finsupp.support_filter] at hv
    rw [entries_map] at hi
    exact (mem_filter.mp hv).2 (hi.trans_le card_image_le)
  change push L x t = _
  conv_rhs => rw [← ez, map_add, Finsupp.add_apply, zero, add_zero]

private theorem atJ {t : Slat H} (ht : ¬ Inside J.range t) : push J z t = 0 := by
  by_contra hn
  have e : t ∈ (z.mapDomain (Slat.map J)).support := Finsupp.mem_support_iff.mpr hn
  obtain ⟨v, _, rfl⟩ := mem_image.mp (Finsupp.mapDomain_support e)
  apply ht
  intro x hx
  rw [entries_map] at hx
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  exact ⟨_, rfl⟩

/-- A private face for every distinct padded tuple suffices at arbitrary
support. There is no parity assumption on the degree. -/
theorem repeated_of_isolated (hd : 4 ≤ d) (hj : Function.Injective J) (hc : 2 ≤ c.natAbs)
    (hb : b ∈ Graded H (d+1)) (eb : bd b = push L z - (c : ℚ) • push J z)
    (h : Isolated d J b) : ∀ s ∈ z.support, (entries s).card ≤ d := by
  let P (s : Slat G) := d < (entries s).card
  let x := z.filter P
  let A := x.support.image (Slat.map J)
  let O := outer J.range d (bd b)
  have info (s) (hs : s ∈ A) : Inside J.range s ∧ d < (entries s).card := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hs
    constructor
    · intro a ha
      rw [entries_map] at ha
      obtain ⟨u, _, rfl⟩ := mem_image.mp ha
      exact ⟨_,rfl⟩
    rw [entries_map, card_image_of_injective _ hj]
    rw [show x = _ from rfl, Finsupp.support_filter] at hv
    exact (mem_filter.mp hv).2
  have dis : Disjoint A O := disjoint_left.mpr fun _ hs ht =>
    (mem_filter.mp ht).2.1 (info _ hs).1
  have bound : (∑ v ∈ A, |bd b v|) ≤ ∑ v ∈ O, |push L x v| := by
    calc
      _ = ∑ v ∈ A ∩ (bd b).support, |bd b v| := by
        symm
        refine sum_subset inter_subset_left ?_
        intro v hv h'
        rw [Finsupp.notMem_support_iff.mp (fun h => h' (mem_inter.mpr ⟨hv,h⟩)), abs_zero]
      _ ≤ ∑ v ∈ inner J d b, |bd b v| := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
        intro v hv
        obtain ⟨ha,hv'⟩ := mem_inter.mp hv
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv', (info _ ha).1⟩, (info _ ha).2⟩
      _ ≤ ∑ v ∈ O, |bd b v| := compare hd hb h
      _ = _ := by
        apply sum_congr rfl
        intro v hv
        obtain ⟨_, hv', hi⟩ := mem_filter.mp hv
        rw [eb, Finsupp.sub_apply, Finsupp.smul_apply, atJ hv', smul_zero, sub_zero]
        exact congrArg abs (high hi).symm
  have ji : Function.Injective (Slat.map J) := by
    obtain ⟨r, hr⟩ := hj.exists_leftInverse
    refine Function.LeftInverse.injective (g := Slat.map r) fun v => ?_
    rw [Slat.map_map, hr.id, Slat.map_id]
  have entry (u) (hu : u ∈ x.support) :
      push L x (u.map J) - bd b (u.map J) = (c : ℚ) * x u := by
    have hv := (info _ (mem_image_of_mem (Slat.map J) hu)).2
    have eq : push L x (u.map J) = push L z (u.map J) := high hv
    rw [eq, eb, Finsupp.sub_apply, sub_sub_cancel, Finsupp.smul_apply, smul_eq_mul,
      show push J z (u.map J) = z u from Finsupp.mapDomain_apply_of_injective ji z u]
    rw [show x = _ from rfl, Finsupp.support_filter] at hu
    exact congrArg ((c : ℚ) * ·) (Finsupp.filter_apply_pos _ _ (mem_filter.mp hu).2).symm
  have norm : |(c : ℚ)| * norm₁ x ≤ norm₁ x := by
    calc
      _ = ∑ v ∈ A, |push L x v - bd b v| := by
        rw [norm₁, mul_sum, show A = _ from rfl, sum_image ji.injOn]
        exact sum_congr rfl fun v hv => by rw [entry v hv, abs_mul]
      _ ≤ ∑ v ∈ A, (|push L x v| + |bd b v|) := sum_le_sum fun _ _ => abs_sub ..
      _ ≤ ∑ v ∈ A ∪ O, |push L x v| := by
        rw [sum_add_distrib, sum_union dis]
        exact add_le_add_right bound _
      _ ≤ norm₁ (push L x) := norm_restrict ..
      _ ≤ norm₁ x := norm_map (Slat.map L) x
  have hlarge : (1 : ℚ) < |(c : ℚ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ← Nat.cast_one (R := ℚ)]
    exact Nat.cast_lt.mpr hc
  intro s hs
  by_contra! h'
  have hn : x ≠ 0 := Finsupp.support_nonempty_iff.mp ⟨s, by
    rw [show x = _ from rfl, Finsupp.support_filter]
    exact mem_filter.mpr ⟨hs, h'⟩⟩
  exact norm.not_gt (lt_mul_of_one_lt_left (norm_pos hn) hlarge)

/-- In even degree the d nonleading faces of each distinct padded tuple
survive. Each other padded tuple can obstruct at most three of them. -/
theorem repeated (hd : 4 ≤ d) (he : Even d) (hj : Function.Injective J) (hc : 2 ≤ c.natAbs)
    (hb : b ∈ Graded H (d+1)) (eb : bd b = push L z - (c : ℚ) • push J z)
    (hs : 3 * (part J b).card < d+3) : ∀ s ∈ z.support, (entries s).card ≤ d :=
  repeated_of_isolated hd hj hc hb eb (fun _ ht hi => find hd he hb ht hi hs)

/-- In particular, two exterior terms in any even degree at least four
suffice when neither term is supported in the padded subgroup. -/
theorem mixed (hd : 4 ≤ d) (he : Even d) (hj : Function.Injective J) (hc : 2 ≤ c.natAbs)
    (hb : b ∈ Graded H (d+1)) (eb : bd b = push L z - (c : ℚ) • push J z)
    (hn : ∀ s ∈ b.support, ¬ ∀ x ∈ entries s, x ∈ J.range) (hs : 3 * b.support.card < d+3) :
    ∀ s ∈ z.support, (entries s).card ≤ d := by
  let R (s : Slat H) := (bd (one s)).support.filter (Inside J.range)
  have size (s) (h : s ∈ b.support) : (R s).card ≤ 1 := by
    have hg : s.len = d+1 ∧ s.head = 1 := (Finsupp.mem_supported _ _).mp hb h
    apply card_le_one.mpr
    intro t ht v hv
    obtain ⟨ht, ht'⟩ := mem_filter.mp ht
    obtain ⟨hv, hv'⟩ := mem_filter.mp hv
    exact PureFace.unique (by omega : 2 ≤ d) J.range s hg.1 hg.2 (hn s h) t v ht hv ht' hv'
  have sub : part J b ⊆ b.support.biUnion R := by
    intro t ht
    obtain ⟨ht, h⟩ := mem_filter.mp ht
    rw [expand b, map_sum] at ht
    obtain ⟨s, hs, ht⟩ := mem_biUnion.mp (Finsupp.support_finsetSum ht)
    rw [map_smul] at ht
    exact mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨Finsupp.support_smul ht, h⟩⟩
  have bound := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ size)
  exact repeated hd he hj hc hb eb (by omega)

#print axioms repeated_of_isolated
#print axioms repeated
#print axioms mixed

end WeightProof.PrivateFace

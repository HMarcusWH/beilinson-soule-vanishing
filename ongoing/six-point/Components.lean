import Diagonal

/-!
# Cutting connected pieces of a diagonal witness

A label on product simplices is constant across each nonzero boundary
incidence of the witness. Each label may have its own missing coset size.
The pieces can use a common subgroup without any agreement on the target.
They may even choose different subgroups when their choices give each
target simplex with distinct vertices a unique piece. Interactions through
an exterior witness do not enter this test.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal WeightProof
open scoped Classical

namespace SixPoint.Components

variable {G ι : Type} [Group G] {d q : ℕ}

/-- A label is constant on incidences between witness simplices and their
normalized faces with nonzero coefficient. -/
def Compatible (label : Slat (G × G) → ι) (a : Chain (G × G)) : Prop :=
  ∀ s ∈ a.support, ∀ t ∈ (bd (one s)).support, label s = label t

/-- All three copies of each tuple with distinct vertices share a label.
No compatibility is needed on tuples with a repeated vertex. -/
def Joined (label : Slat (G × G) → ι) (d : ℕ) (z : Chain G) : Prop :=
  ∀ s ∈ z.support, d < (entries s).card → ∀ i j : Fin 3,
    label (s.map (inc G i)) = label (s.map (inc G j))

/-- If each label selects a subgroup, exactly one label must select its
own copy of every target simplex with distinct vertices. -/
def Covers (label : Slat (G × G) → ι) (d : ℕ) (z : Chain G) (color : ι → Fin 3) : Prop :=
  ∀ s ∈ z.support, d < (entries s).card → ∃! j, label (s.map (inc G (color j))) = j

variable [DecidableEq ι] {label : Slat (G × G) → ι} {a : Chain (G × G)} {z : Chain G}

/-- Restrict to one label, either in the witness or in its boundary. -/
def part (label : Slat (G × G) → ι) (a : Chain (G × G)) (j : ι) : Chain (G × G) :=
  a.filter (fun s => label s = j)

private theorem part_graded (label : Slat (G × G) → ι)
    (ha : a ∈ Graded (G × G) d) (j : ι) : part label a j ∈ Graded (G × G) d := by
  refine (Finsupp.mem_supported _ _).mpr ?_
  unfold part
  rw [Finsupp.support_filter]
  exact fun _ hs => (Finsupp.mem_supported _ _).mp ha (Finset.mem_filter.mp hs).1

private theorem incidence {H : Type} [Group H] {b : Chain H} {t : Slat H} (ht : bd b t ≠ 0) :
    ∃ s ∈ b.support, t ∈ (bd (one s)).support := by
  have he := Finsupp.mem_support_iff.mpr ht
  rw [expand b, map_sum] at he
  obtain ⟨s, hs, hst⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum he)
  rw [map_smul] at hst
  exact ⟨s, hs, Finsupp.support_smul hst⟩

private theorem part_bd (h : Compatible label a) (j : ι) :
    bd (part label a j) = part label (bd a) j := by
  let c := a.filter (fun s => ¬label s = j)
  have he : part label a j + c = a := Finsupp.filter_add_filter_not a (fun s => label s = j)
  have hb : part label (bd (part label a j)) j = bd (part label a j) := by
    refine (Finsupp.filter_eq_self_iff _ _).mpr ?_
    intro t ht
    obtain ⟨s, hs, hst⟩ := incidence ht
    unfold part at hs
    rw [Finsupp.support_filter] at hs
    obtain ⟨hsa, hs'⟩ := Finset.mem_filter.mp hs
    exact (h s hsa _ hst).symm.trans hs'
  have hc : part label (bd c) j = 0 := by
    refine (Finsupp.filter_eq_zero_iff _ _).mpr ?_
    intro t ht
    by_contra hn
    obtain ⟨s, hs, hst⟩ := incidence hn
    unfold c at hs
    rw [Finsupp.support_filter] at hs
    obtain ⟨hsa, hs'⟩ := Finset.mem_filter.mp hs
    exact hs' ((h s hsa _ hst).trans ht)
  have eq := congrArg (fun b => part label (bd b) j) he
  simp only [map_add, part, Finsupp.filter_add] at eq
  rw [← hb, ← add_zero (part label _ j), ← hc]
  exact eq

variable [Fintype ι]

omit [Group G] in
private theorem sum_bound {v : ι → Chain G}
    (hv : ∀ j, (v j).support.card ≤ (part label a j).support.card) :
    (∑ j, v j).support.card ≤ a.support.card := by
  refine (Finset.card_le_card Finsupp.support_finsetSum).trans
    (Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun j _ => hv j)).trans ?_))
  simp only [part, Finsupp.support_filter, Finset.sum_card_fiberwise_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Cut each label separately. The selected subgroups may vary, provided
that the pieces cover each tuple of distinct vertices exactly once. -/
theorem fill {color : ι → Fin 3} {level : ι → ℕ}
    (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hl : Compatible label a) (hc : Covers label d z color)
    (hg : ∀ j, 2 ≤ level j ∧ level j ≤ d+1 ∧
      ∀ s ∈ (part label a j).support, large (color j) (level j) s →
        large (color j) (level j + 1) s) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧
      v.support.card ≤ a.support.card + z.support.card * Degenerate.price d := by
  let Q := fun j s => label (Slat.map (inc G (color j)) s) = j
  have hx (j : ι) : ∃ v ∈ Graded G (d+1), v.support.card ≤ (part label a j).support.card ∧
      bd v = (z.filter (Q j)).filter (count (level j)) := by
    have ep := part_bd hl j
    rw [ea] at ep
    exact reduce_piece (fun t => label t = j) (part_graded label ha j) ep
      (hg j).1 (hg j).2.2
  choose v hv hc' he using hx
  let u := z - bd (∑ j, v j)
  have coeff (s : Slat G) : u s =
      z s - ∑ j, if count (level j) s then (if Q j s then z s else 0) else 0 := by
    simp only [u, Finsupp.sub_apply, map_sum, Finsupp.finsetSum_apply, he, Finsupp.filter_apply]
  have sub : u.support ⊆ z.support := by
    intro s hs
    by_contra hn
    have hn' : z s = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr hn)
    exact Finsupp.mem_support_iff.mp hs (by simp [coeff, hn'])
  have rep (s : Slat G) (hs : s ∈ u.support) : (entries s).card ≤ d := by
    by_contra! h
    obtain ⟨j, hj, hj'⟩ := hc s (sub hs) h
    have hjc : count (level j) s := (hg j).2.1.trans h
    apply Finsupp.mem_support_iff.mp hs
    rw [coeff, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [ite_eq_left hjc, ite_eq_left (show Q j s from hj), sub_self]
    · intro l _ hne
      have hn : ¬ Q l s := fun hl' => hne (hj' l hl')
      simp [hn]
  exact fill_of_reduction hz ((Graded G _).sum_mem fun j _ => hv j)
    (sum_bound hc') sub rep (by unfold u; rw [sub_sub_cancel])

/-- When the three copies of each tuple of distinct vertices are joined,
an arbitrary missing coset size in each label suffices. -/
theorem fill_joined (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hl : Compatible label a) (hj : Joined label d z)
    (hg : ∀ j, Gap d (part label a j)) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧
      v.support.card ≤ a.support.card + z.support.card * Degenerate.price d := by
  unfold Gap at hg
  choose color level hg using hg
  refine fill hz ha ea hl ?_ hg
  intro s hs h
  let j := label (s.map (inc G 0))
  refine ⟨j, hj s hs h _ 0, ?_⟩
  intro l hl'
  exact hl'.symm.trans (hj s hs h _ 0)

/-- No global support limit is needed. Each joined class may contribute
up to `3*q-1` terms to the diagonal witness. -/
theorem fill_small_joined (hz : z ∈ Cycle G (2*q)) (ha : a ∈ Graded (G × G) (2*q+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hl : Compatible label a) (hj : Joined label (2*q) z)
    (hc : ∀ j, (part label a j).support.card < 3*q) :
    ∃ v ∈ Graded G (2*q+1), bd v = z ∧
      v.support.card ≤ a.support.card + z.support.card * Degenerate.price (2*q) :=
  fill_joined hz ha ea hl hj (fun j => gap_of_small (part_graded label ha j) (hc j))

private theorem fixed_gap {b : Chain (G × G)} (hc : b.support.card < d) (i : Fin 3) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ d+1 ∧ ∀ s ∈ b.support, large i k s → large i (k+1) s := by
  by_contra! h
  have hx (n : Fin d) : ∃ s : ↥b.support, large i (n.val+2) s.val ∧ ¬ large i (n.val+3) s.val := by
    obtain ⟨s, hs, hs', hn⟩ := h (n.val+2) (by omega) (by omega)
    exact ⟨⟨s, hs⟩, hs', hn⟩
  choose f hf using hx
  have hlt {x y : Fin d} (heq : f x = f y) : y.val ≤ x.val := by
    by_contra! hy
    have hu := (hf y).1
    rw [← heq] at hu
    obtain ⟨E, hE, hkc, he⟩ := hu
    exact (hf x).2 ⟨E, hE, by omega, he⟩
  have hi : Function.Injective f :=
    fun _ _ heq => Fin.ext (le_antisymm (hlt heq.symm) (hlt heq))
  have hcard := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin, Fintype.card_coe] at hcard
  exact hc.not_ge hcard

/-- Even if different copies of the target lie in unrelated classes,
fewer than `d` witness terms per class give a common choice of subgroup.
Only the boundary incidences of the diagonal witness matter here. -/
theorem fill_small (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hl : Compatible label a) (hc : ∀ j, (part label a j).support.card < d) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧
      v.support.card ≤ a.support.card + z.support.card * Degenerate.price d := by
  choose level hg using fun j => fixed_gap (hc j) 0
  refine fill (color := fun _ => 0) hz ha ea hl ?_ hg
  intro s _ _
  exact ⟨_, rfl, fun _ h => h.symm⟩

#print axioms fill
#print axioms fill_joined
#print axioms fill_small_joined
#print axioms fill_small

end SixPoint.Components

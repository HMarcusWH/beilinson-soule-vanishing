import WedgeKernel

/-!
# Products along all but a small number of pairs

In a graph on at least seven vertices with at most as many missing edges
as vertices, a vertex of maximum degree has at least `n-3` neighbors.
Some two of those neighbors are joined. At most one vertex lies outside
both the neighborhood and all vertices adjacent to that neighborhood.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open scoped Classical

namespace WeightProof.GoodPairs

variable {n : ℕ}

/-- An edge outside the excluded set, with either ordering permitted. -/
def Good (E : Finset (WedgeIndex n)) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ a : WedgeIndex n, ((a.val.1=i ∧ a.val.2=j) ∨ (a.val.1=j ∧ a.val.2=i)) → a ∉ E

private def bad (E : Finset (WedgeIndex n)) : Finset (Fin n × Fin n) :=
  E.image (fun a => a.val) ∪ E.image (fun a => a.val.swap)

private theorem bad_card {E : Finset (WedgeIndex n)} (hc : E.card ≤ n) :
    (bad E).card ≤ 2*n := by
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans hc)
    (Finset.card_image_le.trans hc))

private theorem mem_bad {E : Finset (WedgeIndex n)} {i j : Fin n} (h : i ≠ j)
    (hn : ¬Good E i j) : (i,j) ∈ bad E ∧ (j,i) ∈ bad E := by
  unfold Good at hn
  push Not at hn
  obtain ⟨a, ha, he⟩ := hn h
  have ha₁ : a.val ∈ E.image (fun b => b.val) := Finset.mem_image.mpr ⟨a, he, rfl⟩
  have ha₂ : a.val.swap ∈ E.image (fun b => b.val.swap) := Finset.mem_image.mpr ⟨a, he, rfl⟩
  have h₁ : a.val ∈ bad E := Finset.mem_union.mpr (.inl ha₁)
  have h₂ : a.val.swap ∈ bad E := Finset.mem_union.mpr (.inr ha₂)
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h₁, h₂⟩
  · exact ⟨h₂, h₁⟩

private theorem adjacent (hn : 7 ≤ n) {E : Finset (WedgeIndex n)} (hc : E.card ≤ n)
    {i k : Fin n} (h : i ≠ k) {S : Finset (Fin n)} (hs : n-3 ≤ S.card)
    (hi : i ∉ S) (hk : k ∉ S) :
    ∃ j ∈ S, Good E i j ∨ Good E k j := by
  by_contra! hno
  let T : Finset (Fin n) := {i,k}
  have dis : Disjoint T S := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hi
    · rwa [Finset.mem_singleton.mp hx]
  have hb (x) (hx : x ∈ T) (y) (hy : y ∈ S) : (x,y) ∈ bad E ∧ (y,x) ∈ bad E := by
    refine mem_bad (fun hxy => Finset.disjoint_left.mp dis hx (hxy ▸ hy)) ?_
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (hno y hy).1
    rw [Finset.mem_singleton.mp hx]
    exact (hno y hy).2
  have hsub : T ×ˢ S ∪ S ×ˢ T ⊆ bad E := by
    rintro ⟨x,y⟩ hm
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨hx, hy⟩ := Finset.mem_product.mp hm
      exact (hb x hx y hy).1
    · obtain ⟨hx, hy⟩ := Finset.mem_product.mp hm
      exact (hb y hy x hx).2
  have d : Disjoint (T ×ˢ S) (S ×ˢ T) := Finset.disjoint_left.mpr
    (fun _ hx hy => Finset.disjoint_left.mp dis (Finset.mem_product.mp hx).1
      (Finset.mem_product.mp hy).1)
  have he := (Finset.card_le_card hsub).trans (bad_card hc)
  rw [Finset.card_union_of_disjoint d, Finset.card_product, Finset.card_product,
    show T.card = 2 from Finset.card_pair h] at he
  omega

/-- Two distinct vertices cannot both miss every third vertex. -/
theorem common (hn : 7 ≤ n) (E : Finset (WedgeIndex n)) (hc : E.card ≤ n)
    {i k : Fin n} (h : i ≠ k) :
    ∃ j, j ≠ i ∧ j ≠ k ∧ (Good E i j ∨ Good E k j) := by
  let S : Finset (Fin n) := ({i,k} : Finset (Fin n))ᶜ
  have hs : n-3 ≤ S.card := by
    rw [show S = _ from rfl, Finset.card_compl, Fintype.card_fin, Finset.card_pair h]
    omega
  obtain ⟨j, hj, he⟩ := adjacent hn hc h hs (by simp [S]) (by simp [S])
  simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  exact ⟨j, hj.1, hj.2, he⟩

private def missed (E : Finset (WedgeIndex n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => ¬Good E i j

private theorem total {E : Finset (WedgeIndex n)} (hc : E.card ≤ n) :
    ∑ i, (missed E i).card ≤ 3*n := by
  let D := (Finset.univ : Finset (Fin n)).image (fun i => (i,i))
  let B := bad E ∪ D
  have hcard : D.card ≤ n := Finset.card_image_le.trans (Finset.card_fin _).le
  have hb : B.card ≤ 3*n := (Finset.card_union_le _ _).trans
    ((Nat.add_le_add (bad_card hc) hcard).trans (by omega))
  have hi (i : Fin n) : (missed E i).card ≤ (B.filter (fun p => p.1 = i)).card := by
    refine Finset.card_le_card_of_injOn (fun j => (i,j)) ?_
      (fun a _ b _ he => congrArg Prod.snd he)
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_, rfl⟩
    by_cases h : i = j
    · subst j
      exact .inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    exact .inl (mem_bad h (Finset.mem_filter.mp hj).2).1
  refine (Finset.sum_le_sum (fun i _ => hi i)).trans ?_
  rw [Finset.sum_card_fiberwise_eq_card_filter B Finset.univ Prod.fst]
  exact (Finset.card_filter_le _ _).trans hb

private theorem cluster (hn : 7 ≤ n) {E : Finset (WedgeIndex n)} (hc : E.card ≤ n) :
    ∃ (c : Fin n) (S : Finset (Fin n)), n-3 ≤ S.card ∧
      (∀ j ∈ S, Good E j c) ∧ ∃ a ∈ S, ∃ b ∈ S, Good E a b := by
  let f := fun i => (missed E i).card
  obtain ⟨c, _, hmin⟩ := Finset.exists_min_image Finset.univ f
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have bound : ∑ i, f i ≤ 3*n := total hc
  have hm : f c ≤ 3 := by
    by_contra! h
    have hh := (Finset.sum_le_sum (s := Finset.univ) (fun i hi =>
      show 4 ≤ f i from h.trans_le (hmin i hi))).trans bound
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hh
    omega
  let S := (missed E c)ᶜ
  have hcard : S.card = n - f c := by
    rw [show S = _ from rfl, Finset.card_compl, Fintype.card_fin]
  have hs : n-3 ≤ S.card := by omega
  have good (j : Fin n) (hj : j ∈ S) : Good E j c := by
    have g : Good E c j := by simpa [S, missed] using hj
    exact ⟨g.1.symm, fun a ha => g.2 a ha.symm⟩
  refine ⟨c, S, hs, good, ?_⟩
  by_contra! hno
  have large (j : Fin n) (hj : j ∈ S) : S.card ≤ f j := by
    refine Finset.card_le_card ?_
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno j hj k hk⟩
  by_cases h : 5 ≤ S.card
  · have hh := Finset.sum_le_sum (s := S) (fun i hi =>
      show 5 ≤ f i from h.trans (large i hi))
    have h' := hh.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => Nat.zero_le _)).trans bound)
    rw [Finset.sum_const, smul_eq_mul] at h'
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have he : f c = 3 := by omega
  have hlt : ∑ _i : Fin n, 3 < ∑ i, f i := by
    refine Finset.sum_lt_sum (fun i hi => he ▸ hmin i hi) ?_
    exact ⟨j, Finset.mem_univ _, lt_of_lt_of_le (by omega) (large j hj)⟩
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hlt
  omega

/-- The exceptional coordinate can be chosen from the excluded pairs
alone, before the field and the diagonal values are specified. -/
theorem collapse (hn : 7 ≤ n) (E : Finset (WedgeIndex n)) (hc : E.card ≤ n) :
    ∃ i : Fin n, ∀ {F : Type} [Field F] (x : Fin n → F),
      (∀ a b, Good E a b → x a * x b = 1) → ∃ t, t*t = 1 ∧ ∀ j, j ≠ i → x j = t := by
  obtain ⟨c, S, hs, hg, a, ha, b, hb, hab⟩ := cluster hn hc
  let near : Fin n → Prop := fun j => j ∈ S ∨ ∃ k ∈ S, Good E j k
  have one : ∃ i : Fin n, ∀ j, j ≠ i → near j := by
    by_cases h : ∀ j, near j
    · exact ⟨c, fun j _ => h j⟩
    push Not at h
    obtain ⟨i, hi⟩ := h
    refine ⟨i, fun j hji => ?_⟩
    by_contra hj
    obtain ⟨k, hk, h⟩ := adjacent hn hc hji hs (fun h => hj (.inl h)) (fun h => hi (.inl h))
    rcases h with h | h
    · exact hj (.inr ⟨k, hk, h⟩)
    · exact hi (.inr ⟨k, hk, h⟩)
  obtain ⟨i, hi⟩ := one
  refine ⟨i, ?_⟩
  intro F inst x h
  let t := (x c)⁻¹
  have all (j) (hj : j ∈ S) : x j = t := eq_inv_of_mul_eq_one_left (h _ _ (hg j hj))
  have square : t*t = 1 := by simpa only [all a ha, all b hb] using h a b hab
  refine ⟨t, square, ?_⟩
  intro j hj
  rcases hi j hj with hjs | ⟨k, hk, h'⟩
  · exact all j hjs
  have he := h j k h'
  rw [all k hk] at he
  exact (eq_inv_of_mul_eq_one_left he).trans (eq_inv_of_mul_eq_one_left square).symm

#print axioms common
#print axioms collapse

end WeightProof.GoodPairs

import Sharp

/-!
# Counting neighbors of a mixed top simplex

Consider the three subgroups given by the diagonal and factor inclusions.
When a simplex has all but one of its distinct vertices in a right coset,
deleting any vertex of the coset leaves a face requiring cancellation.
A single other simplex can cancel at most two such faces. In the case
where both simplices have a unique outsider, that vertex fixes the
translation. Three shared deletions would then identify the entire ordered
tuple, since its restrictions to pairs determine it.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.Sharp WeightProof
open scoped Classical

namespace SixPoint.TopLayer

variable {X G : Type} {q d : ℕ}

private def trace (u v : X) : Slat X → List X
  | tip a => if a = u ∨ a = v then [a] else []
  | add a t => if a = u ∨ a = v then a :: trace u v t else trace u v t

private theorem determined {s t : Slat X} (hl : s.len = t.len)
    (h : ∀ u v, trace u v s = trace u v t) : s = t := by
  induction s generalizing t with
  | tip a =>
    cases t with
    | tip b =>
      have e := h a b
      simp only [trace, true_or, or_true, ite_true, List.cons.injEq, and_true] at e
      exact congrArg tip e
    | add => simp [len] at hl
  | add a s ih =>
    cases t with
    | tip => simp [len] at hl
    | add b t =>
      have he : a = b := by
        have e := h a b
        simp [trace] at e
        exact e.1
      subst b
      refine congrArg (add a) (ih (Nat.succ.inj hl) ?_)
      intro u v
      have e := h u v
      by_cases hn : a = u ∨ a = v <;> simpa only [trace, hn, ite_true, ite_false,
        List.cons.injEq, true_and] using e

private theorem omitted {s t : Slat X} (ht : s.Touches t) {x u v : X}
    (hs : x ∈ entries s) (hx : x ∉ entries t) (hu : x ≠ u) (hv : x ≠ v) :
    trace u v s = trace u v t := by
  induction ht with
  | first a s =>
    rw [entries] at hs
    have e := (Finset.mem_insert.mp hs).resolve_right hx
    subst a
    simp [trace, hu, hv]
  | second a b =>
    simp [entries] at hx hs
    have e := hs.resolve_left hx
    subst b
    simp [trace, hu, hv]
  | later a ht ih =>
    simp only [entries, Finset.mem_insert, not_or] at hs hx
    rw [trace, trace, ih (hs.resolve_left hx.1) hx.2]

private theorem touches_map {s t : Slat X} (ht : s.Touches t) (f : X → X) :
    (s.map f).Touches (t.map f) := by
  induction ht with
  | first => exact .first ..
  | second => exact .second ..
  | later _ _ ih => exact .later _ ih

variable [Group G] {i : Fin 3} {s w : Slat (G × G)} {a : Chain (G × G)} {z : Chain G}
  {E B : Finset (G × G)} {y : G × G}

private def shared (s w : Slat (G × G)) (x g : G × G) : Prop :=
  ∃ t, s.Touches t ∧ x ∉ entries t ∧ w.Touches (t.tag g)

private theorem pair_bound (hl : s.len = w.len) (hs : s.head = 1) (hw : w.head = 1)
    (hne : w ≠ s) (g : G × G) (hB : B ⊆ entries s)
    (hm : ∀ x ∈ B, x*g ∈ entries w ∧ shared s w x g) : B.card ≤ 2 := by
  by_contra! h
  have he : s.tag g = w := by
    refine determined ((len_tag s g).trans hl) ?_
    intro u v
    have hex : ∃ x ∈ B, x*g ≠ u ∧ x*g ≠ v := by
      by_contra! hn
      have hsub : B.image (· * g) ⊆ {u,v} := by
        intro t ht
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr
          (fun hu => Finset.mem_singleton.mpr (hn x hx hu)))
      have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [Finset.card_image_of_injective _ (fun _ _ => mul_right_cancel),
        Finset.card_singleton] at hc
      omega
    obtain ⟨x, hx, hu, hv⟩ := hex
    obtain ⟨hx', t, ht, hxt, hw'⟩ := hm x hx
    have hs' : x*g ∈ entries (s.tag g) := by
      rw [tag, entries_map]
      exact Finset.mem_image.mpr ⟨x, hB hx, rfl⟩
    have hn' : x*g ∉ entries (t.tag g) := by
      rw [tag, entries_map]
      intro hmem
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hmem
      exact hxt (mul_right_cancel he ▸ hb)
    exact (omitted (touches_map ht (· * g)) hs' hn' hu hv).trans
      (omitted hw' hx' hn' hu hv).symm
  have eg := congrArg head he
  rw [head_tag, hs, hw, one_mul] at eg
  rw [eg, tag_one] at he
  exact hne he.symm

private theorem bound (hd : 4 ≤ d) (he : E.card = d+1) (hE : E ⊆ entries s)
    (h : ∀ a ∈ E, ∀ b ∈ E, same i a b) (hn : ∀ b ∈ E, ¬ same i y b)
    (hs : s.len = d+1 ∧ s.head = 1) (hw : w.len = d+1 ∧ w.head = 1)
    (hne : w ≠ s) (hl : large i d w) (hB : B ⊆ E)
    (hm : ∀ x ∈ B, ∃ g, Fits E x y g w ∧ shared s w x g) : B.card ≤ 2 := by
  choose! f hf' using hm
  by_cases hh : large i (d+1) w
  · obtain ⟨F, hF, hf, h'⟩ := hh
    let T := entries w \ F
    have hc : T.card ≤ 1 := by
      unfold T
      rw [Finset.card_sdiff_of_subset hF]
      have := entries_le w
      omega
    have ho (x) (hx : x ∈ B) : y * f x ∈ T := Finset.mem_sdiff.mpr
      ⟨(hf' x hx).1.1, outsider hd he (hB hx) hn hw.1 hF (by omega) h' (hf' x hx).1⟩
    by_cases hb : 1 < B.card
    · obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      refine pair_bound (hs.1.trans hw.1.symm) hs.2 hw.2 hne (f b) (hB.trans hE) ?_
      intro x hx
      obtain ⟨x', hx', hne'⟩ := Finset.exists_mem_ne
        hb x
      have ex : f b = f x := mul_left_cancel (Finset.card_le_one.mp hc _ (ho b hb') _ (ho x hx))
      have ex' : f b = f x' := mul_left_cancel (Finset.card_le_one.mp hc _ (ho b hb') _ (ho x' hx'))
      exact ⟨by rw [ex']; exact (hf' x' hx').1.2 x (hB hx) hne'.symm,
        by rw [ex]; exact (hf' x hx).2⟩
    · omega
  · obtain ⟨F, hF, hf, h'⟩ := hl
    have hc : B.card ≤ (entries w \ F).card := by
      refine Finset.card_le_card_of_injOn (fun x => y * f x) ?_ ?_
      · intro x hx
        exact Finset.mem_sdiff.mpr
          ⟨(hf' x hx).1.1, outsider hd he (hB hx) hn hw.1 hF hf h' (hf' x hx).1⟩
      · intro x hx x' hx' eq
        have e : f x = f x' := mul_left_cancel eq
        by_contra hn'
        apply hh
        refine ⟨E.image (· * f x), ?_, ?_, ?_⟩
        · intro t ht
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
          by_cases he' : u = x
          · rw [e]
            exact (hf' x' hx').1.2 u hu (he'.symm ▸ hn')
          exact (hf' x hx).1.2 u hu he'
        · rw [Finset.card_image_of_injective _ (fun _ _ => mul_right_cancel), he]
        · intro u hu v hv
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
          exact same_mul (h b hb c hc) _
    rw [Finset.card_sdiff_of_subset hF] at hc
    have := entries_le w
    omega

/-- Other mixed witness terms with at least `d` vertices in one coset and
a nonzero normalized face in common with the specified term. -/
def neighbors (a : Chain (G × G)) (i : Fin 3) (d : ℕ) (s : Slat (G × G)) :=
  a.support.filter fun w => w ≠ s ∧ large i d w ∧
    (¬ ∀ x ∈ entries w, ∀ y ∈ entries w, same i x y) ∧
    ∃ t, bd (one s) t ≠ 0 ∧ bd (one w) t ≠ 0

/-- An outsider forces at least `⌈(d+1)/2⌉` neighbors. This estimate
is independent of the total support of the witness. -/
theorem neighborhood (hd : 4 ≤ d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hs : s ∈ a.support) (hl : large i (d+1) s)
    (hn : ¬ ∀ x ∈ entries s, ∀ y ∈ entries s, same i x y) :
    d+1 ≤ (neighbors a i d s).card * 2 := by
  obtain ⟨E, hE, hke, he⟩ := hl
  have hex : ¬ entries s ⊆ E := fun h => hn (fun _ hx _ hy => he _ (h hx) _ (h hy))
  obtain ⟨y, hy, hy'⟩ := Finset.not_subset.mp hex
  have hslen : s.len = d+1 := ((Finsupp.mem_supported _ _).mp ha hs).1
  have hf := entries_le s
  have hsu : insert y E ⊆ entries s := Finset.insert_subset hy hE
  have hcard := Finset.card_le_card hsu
  rw [Finset.card_insert_of_notMem hy'] at hcard
  have eq : entries s = insert y E := (Finset.eq_of_subset_of_card_le hsu (by
    rw [Finset.card_insert_of_notMem hy']; omega)).symm
  have hye : ∀ b ∈ E, ¬ same i y b := by
    intro b hb h
    apply hn
    rw [eq]
    exact coset _ _ _ he ⟨b, hb, h⟩
  have ec : E.card = d+1 := by omega
  let B := fun w => E.filter (fun x => ∃ g, Fits E x y g w ∧ shared s w x g)
  have hc : E ⊆ (neighbors a i d s).biUnion B := by
    intro x hx
    obtain ⟨w, hw, hne, hwl, g, hg, t, ht, hxt, hw', hbs, hbw⟩ :=
      needs_partner hd hslen hs ea ec hx eq hy' he hye
    obtain ⟨u, hu, hux⟩ := Finset.exists_mem_ne (by omega : 1 < E.card) x
    have mix : ¬ ∀ x ∈ entries w, ∀ y ∈ entries w, same i x y := by
      intro hp
      exact hye u hu (by simpa using same_mul (hp _ hg.1 _ (hg.2 u hu hux)) g⁻¹)
    exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hne, hwl, mix, _, hbs, hbw⟩,
      Finset.mem_filter.mpr ⟨hx, g, hg, t, ht, hxt, hw'⟩⟩
  have hk (w) (hw : w ∈ neighbors a i d s) : (B w).card ≤ 2 := by
    obtain ⟨hw, hne, hwl, _⟩ := Finset.mem_filter.mp hw
    exact bound hd ec hE he hye ((Finsupp.mem_supported _ _).mp ha hs)
      ((Finsupp.mem_supported _ _).mp ha hw) hne hwl (Finset.filter_subset _ _)
      (fun _ hx => (Finset.mem_filter.mp hx).2)
  exact ec.ge.trans ((Finset.card_le_card hc).trans
    ((Finset.card_biUnion_le_card_mul _ _ _ hk)))

/-- A local condition on one of the three subgroups suffices at any
total support. -/
theorem fill_sparse (hd : 4 ≤ d) (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (h : ∀ s ∈ a.support, large i (d+1) s → (neighbors a i d s).card * 2 ≤ d) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧ v.support.card ≤ a.support.card +
      (z.support.card + a.support.card * (d+2)) * Degenerate.price d := by
  refine fill_pure (i := i) (by omega) hz ha ea ?_
  intro s hs hl
  by_contra hn
  have := neighborhood hd ha ea hs hl hn
  exact (h s hs hl).not_gt this

/-- The witness terms near the maximum must still meet two different cosets. -/
def mixedLayer (a : Chain (G × G)) (i : Fin 3) (d : ℕ) :=
  a.support.filter fun t => large i d t ∧
    ¬ ∀ x ∈ entries t, ∀ y ∈ entries t, same i x y

theorem thick (hq : 2 ≤ q) (ha : a ∈ Graded (G × G) (2*q+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hs : s ∈ a.support) (hl : large i (2*q+1) s)
    (hn : ¬ ∀ x ∈ entries s, ∀ y ∈ entries s, same i x y) :
    q+2 ≤ (mixedLayer a i (2*q)).card := by
  have hc := neighborhood (by omega) ha ea hs hl hn
  have sub : insert s (neighbors a i (2*q) s) ⊆ mixedLayer a i (2*q) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Finset.mem_filter.mpr ⟨hs, smaller hl (by omega), hn⟩
    obtain ⟨hw, _, hl', hm, _⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hw, hl', hm⟩
  have hu := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (fun hj => (Finset.mem_filter.mp hj).2.1 rfl)] at hu
  omega

/-- At the numerical limit, every term lies in one of the three mixed layers. -/
theorem saturated (hq : 2 ≤ q) (ha : a ∈ Graded (G × G) (2*q+1))
    (h : ∀ i, q+2 ≤ (mixedLayer a i (2*q)).card)
    (hc : a.support.card ≤ 3*(q+2)) :
    ∀ s ∈ a.support, ∃ i, large i (2*q) s ∧
      ¬ ∀ x ∈ entries s, ∀ y ∈ entries s, same i x y := by
  let T := fun i => mixedLayer a i (2*q)
  have dis : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint T := by
    intro i _ j _ hne
    refine Finset.disjoint_left.mpr ?_
    intro s hs ht
    obtain ⟨hsa, hs', _⟩ := Finset.mem_filter.mp hs
    exact hne (unique_direction ((Finsupp.mem_supported _ _).mp ha hsa).1
      (smaller hs' (by omega)) (smaller (Finset.mem_filter.mp ht).2.1 (by omega)))
  have he : Finset.univ.biUnion T ⊆ a.support := by
    intro s hs
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.mem_filter.mp hi).1
  have eq : Finset.univ.biUnion T = a.support := by
    apply Finset.eq_of_subset_of_card_le he
    rw [Finset.card_biUnion dis]
    have hk := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      show q+2 ≤ (T i).card from h i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hk
    exact hc.trans hk
  intro t ht
  rw [← eq] at ht
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

private theorem reserve (hq : 2 ≤ q) (hn : ¬ Gap (2*q) a)
    (hs : s ∈ a.support) (hl : large i (2*q+1) s) :
    (neighbors a i (2*q) s).card + 1 + (q-2) ≤ (layer a q i).card := by
  let U := insert s (neighbors a i (2*q) s)
  have hu : ∀ t ∈ U, t ∈ a.support ∧ large i (2*q) t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨hs, smaller hl (by omega)⟩
    obtain ⟨ht, _, hl', _⟩ := Finset.mem_filter.mp ht
    exact ⟨ht, hl'⟩
  have hi : U ⊆ layer a q i := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨(hu _ ht).1, smaller (hu _ ht).2 (by omega)⟩
  unfold Gap at hn
  push Not at hn
  have hx (n : Fin (q-2)) : ∃ t : ↥(layer a q i \ U),
      large i (q+2+n.val) t.val ∧ ¬ large i (q+2+n.val+1) t.val := by
    obtain ⟨u, h, h', hn'⟩ := hn i (q+2+n.val) (by omega) (by omega)
    have hnu : u ∉ U := fun ht => hn' (smaller (hu u ht).2 (by omega))
    exact ⟨⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨h, smaller h' (by omega)⟩, hnu⟩⟩, h', hn'⟩
  choose f hf using hx
  have hlt {x y : Fin (q-2)} (heq : f x = f y) : y.val ≤ x.val := by
    by_contra! hy
    have h := (hf y).1
    rw [← heq] at h
    exact (hf x).2 (smaller h (by omega))
  have hf' : Function.Injective f :=
    fun _ _ heq => Fin.ext (le_antisymm (hlt heq.symm) (hlt heq))
  have hcard := Fintype.card_le_of_injective f hf'
  rw [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset hi] at hcard
  have he : U.card = (neighbors a i (2*q) s).card + 1 :=
    Finset.card_insert_of_notMem (fun hj => (Finset.mem_filter.mp hj).2.1 rfl)
  have := Finset.card_le_card hi
  omega

/-- In even degree `2*q ≥ 4`, fewer than `6*q` terms in the diagonal
witness suffice for a uniform filling in the original group. -/
theorem fill (hq : 2 ≤ q) (hz : z ∈ Cycle G (2*q)) (ha : a ∈ Graded (G × G) (2*q+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hc : a.support.card < 6*q) :
    ∃ v ∈ Graded G (2*q+1), bd v = z ∧ v.support.card ≤ a.support.card +
      (z.support.card + a.support.card * (2*q+2)) * Degenerate.price (2*q) := by
  by_cases hg : Gap (2*q) a
  · obtain ⟨v, hv, he, hk⟩ := fill_of_gap hz ha ea hg
    exact ⟨v, hv, he, hk.trans (Nat.add_le_add (le_refl _)
      (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))⟩
  obtain ⟨i, hi⟩ := light (m := 2*q-1) ha (by omega)
  refine fill_sparse (i := i) (by omega) hz ha ea ?_
  intro t ht hl
  have := reserve hq hg ht hl
  omega

#print axioms neighborhood
#print axioms fill_sparse
#print axioms thick
#print axioms saturated
#print axioms fill

end SixPoint.TopLayer

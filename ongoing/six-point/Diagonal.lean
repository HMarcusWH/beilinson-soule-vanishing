import SmallBudget
import Degenerate
import WeightProof.FiniteStage

/-!
# Cutting a diagonal witness at a missing coset size

For each of the diagonal and the two factor subgroups, count the maximum
number of distinct vertices in a single right coset. Deleting a vertex
decreases the count by at most one. A missing value on the support of a
witness thus allows one to cut the chain and its boundary compatibly.
In degree `2*q`, the top `q` relevant values for each of the three subgroups
require disjoint sets of witness terms. If a value is missing, projection
of the cut chain fills all terms of the cycle above the cut.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.SmallBudget WeightProof
open scoped Classical

namespace SixPoint.Diagonal

variable {X Y G : Type} {q k d : ℕ}

theorem mem_entries {x : X} {s : Slat X} : x ∈ entries s ↔ vertex s x := by
  induction s with
  | tip a => simp [entries, vertex]
  | add a t ih => simp [entries, vertex, ih]

theorem entries_map [DecidableEq Y] (f : X → Y) (s : Slat X) :
    entries (s.map f) = (entries s).image f := by
  ext x
  simp only [mem_entries, vertex_map, Finset.mem_image]

theorem entries_le (s : Slat X) : (entries s).card ≤ s.len + 1 := by
  induction s with
  | tip => simp [entries, len]
  | add a s ih =>
    rw [entries, len]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)

variable [Group G]

/-- The diagonal (0), first factor (1) and second factor (2). -/
def inc (G : Type) [Group G] : Fin 3 → G →* G × G
  | 0 => diag G
  | 1 => MonoidHom.inl G G
  | 2 => MonoidHom.inr G G

def proj (G : Type) [Group G] : Fin 3 → G × G →* G
  | 0 => MonoidHom.fst G G
  | 1 => MonoidHom.fst G G
  | 2 => MonoidHom.snd G G

theorem retract (i : Fin 3) : (proj G i).comp (inc G i) = MonoidHom.id G := by
  fin_cases i <;> rfl

/-- Vertices in the same right coset. The indices are the diagonal (0),
the first factor (1), and the second factor (2). -/
def same (i : Fin 3) (x y : G × G) : Prop :=
  match i with
  | 0 => x.1 * y.1⁻¹ = x.2 * y.2⁻¹
  | 1 => x.2 = y.2
  | 2 => x.1 = y.1

theorem same_mul {i : Fin 3} {x y : G × G} (h : same i x y) (a : G × G) :
    same i (x*a) (y*a) := by
  fin_cases i <;>
    simpa [same, mul_inv_rev, ← mul_assoc] using h

theorem meet {i j : Fin 3} (hne : i ≠ j) {x y : G × G}
    (hi : same i x y) (hj : same j x y) : x = y := by
  fin_cases i <;> fin_cases j <;> simp [same] at hi hj hne
  all_goals
    first
    | rw [hj, mul_inv_cancel, mul_inv_eq_one] at hi
    | rw [hj, mul_inv_cancel, eq_comm, mul_inv_eq_one] at hi
    | rw [hi, mul_inv_cancel, mul_inv_eq_one] at hj
    | rw [hi, mul_inv_cancel, eq_comm, mul_inv_eq_one] at hj
    | exact Prod.ext (by assumption) (by assumption)
  all_goals exact Prod.ext (by assumption) (by assumption)

/-- A right coset of subgroup `i` contains at least `k` distinct vertices. -/
def large (i : Fin 3) (k : ℕ) (s : Slat (G × G)) : Prop :=
  ∃ E ⊆ entries s, k ≤ E.card ∧ ∀ x ∈ E, ∀ y ∈ E, same i x y

theorem translate {i : Fin 3} {s : Slat (G × G)}
    (h : large i k s) (a : G × G) : large i k (s.tag a) := by
  obtain ⟨E, hE, hk, hs⟩ := h
  refine ⟨E.image (· * a), ?_, ?_, ?_⟩
  · rw [tag, entries_map]
    exact Finset.image_mono (· * a) hE
  · rwa [Finset.card_image_of_injective _ (fun _ _ => mul_right_cancel)]
  · intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact same_mul (hs u hu v hv) a

theorem face_up {i : Fin 3} {s t : Slat (G × G)} (ht : s.Touches t)
    (h : large i k t.core) : large i k s := by
  have hc := translate h t.head
  rw [tag_core] at hc
  obtain ⟨E, hE, hk, hs⟩ := hc
  exact ⟨E, fun _ hx => mem_entries.mpr (vertex_up ht (mem_entries.mp (hE hx))), hk, hs⟩

theorem face_down {i : Fin 3} {s t : Slat (G × G)} (ht : s.Touches t)
    (h : large i (k+1) s) : large i k t.core := by
  obtain ⟨E, hE, hk, hs⟩ := h
  obtain ⟨v, hv⟩ := missing ht
  apply translate (s := t) (a := t.head⁻¹)
  refine ⟨E.erase v, ?_, ?_, fun x hx y hy =>
    hs x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩
  · intro x hx
    obtain ⟨hn, he⟩ := Finset.mem_erase.mp hx
    exact mem_entries.mpr ((hv x (mem_entries.mp (hE he))).resolve_left hn)
  · rw [Finset.card_erase_eq_ite]
    split <;> omega

theorem unique_direction {i j : Fin 3} {s : Slat (G × G)}
    (hlen : s.len = 2*q+1) (hi : large i (q+2) s) (hj : large j (q+2) s) : i = j := by
  by_contra hne
  obtain ⟨E, hE, hkc, he⟩ := hi
  obtain ⟨F, hF, hlc, hf⟩ := hj
  have hc : (E ∩ F).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨hxe, hxf⟩ := Finset.mem_inter.mp hx
    obtain ⟨hye, hyf⟩ := Finset.mem_inter.mp hy
    exact meet hne (he x hxe y hye) (hf x hxf y hyf)
  have heq := Finset.card_union_add_card_inter E F
  have hu := (Finset.card_le_card (Finset.union_subset hE hF)).trans (entries_le s)
  omega

theorem smaller {i : Fin 3} {s : Slat (G × G)} {l : ℕ}
    (h : large i k s) (hkl : l ≤ k) : large i l s := by
  obtain ⟨E, hE, hk, hs⟩ := h
  exact ⟨E, hE, hkl.trans hk, hs⟩

/-- For at least one of the three subgroups, the largest number of distinct
vertices in a right coset never takes the value `k` on the witness support,
for some `k` between two and the number of vertices of a boundary face. -/
def Gap (d : ℕ) (a : Chain (G × G)) : Prop :=
  ∃ (i : Fin 3) (k : ℕ), 2 ≤ k ∧ k ≤ d+1 ∧
    ∀ s ∈ a.support, large i k s → large i (k+1) s

/-- If all three subgroups realize each maximum from `q+2` to `2*q+1`,
their witnesses are `3*q` different simplices. -/
theorem gap_of_small {a : Chain (G × G)} (ha : a ∈ Graded (G × G) (2*q+1))
    (hc : a.support.card < 3*q) : Gap (2*q) a := by
  unfold Gap
  by_contra! h
  have hx (p : Fin 3 × Fin q) : ∃ s : ↥a.support,
      large p.1 (q+2+p.2.val) s.val ∧ ¬ large p.1 (q+2+p.2.val+1) s.val := by
    obtain ⟨s, hs, hs', hn⟩ := h p.1 (q+2+p.2.val) (by omega) (by omega)
    exact ⟨⟨s, hs⟩, hs', hn⟩
  choose f hf using hx
  have hinj : Function.Injective f := by
    intro x y heq
    obtain ⟨hxx, hnx⟩ := hf x
    obtain ⟨hyy, hny⟩ := hf y
    rw [← heq] at hyy hny
    have e : x.1 = y.1 := unique_direction ((Finsupp.mem_supported _ _).mp ha (f x).property).1
      (smaller hxx (by omega)) (smaller hyy (by omega))
    rw [← e] at hyy hny
    refine Prod.ext e (Fin.ext ?_)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnx (smaller hyy (by omega))
    · exact hny (smaller hxx (by omega))
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe] at hcard
  exact hc.not_ge hcard

private theorem cut_bd {a : Chain (G × G)} {i : Fin 3}
    (hg : ∀ s ∈ a.support, large i k s → large i (k+1) s) :
    bd (a.filter (large i k)) = (bd a).filter (large i k) := by
  let P := large (G := G) i k
  let b := a.filter P
  let c := a.filter (fun s => ¬P s)
  have hab : b + c = a := Finsupp.filter_add_filter_not a P
  have hb : (bd b).filter P = bd b := by
    refine (Finsupp.filter_eq_self_iff _ _).mpr ?_
    intro t ht
    obtain ⟨s, hs, u, hu, rfl⟩ := face_of_boundary ht
    unfold b at hs
    rw [Finsupp.support_filter] at hs
    obtain ⟨hsa, hs'⟩ := Finset.mem_filter.mp hs
    exact face_down hu (hg _ hsa hs')
  have hc : (bd c).filter P = 0 := by
    refine (Finsupp.filter_eq_zero_iff _ _).mpr ?_
    intro t ht
    by_contra hn
    obtain ⟨s, hs, u, hu, rfl⟩ := face_of_boundary hn
    unfold c at hs
    rw [Finsupp.support_filter] at hs
    exact (Finset.mem_filter.mp hs).2 (face_up hu ht)
  change bd b = (bd a).filter P
  rw [← hab, map_add, Finsupp.filter_add, hb, hc, add_zero]

theorem on_inc (j : Fin 3) (s : Slat G) {x y : G × G}
    (hx : x ∈ entries (s.map (inc G j))) (hy : y ∈ entries (s.map (inc G j))) :
    same j x y := by
  rw [entries_map] at hx hy
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
  fin_cases j <;> rfl

theorem large_inc (i j : Fin 3) (hk : 2 ≤ k) (s : Slat G) :
    large i k (s.map (inc G j)) ↔ i = j ∧ k ≤ (entries s).card := by
  constructor
  · rintro ⟨E, hE, hkc, he⟩
    refine ⟨?_, ?_⟩
    · by_contra hn
      have h1 : E.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy =>
        meet hn (he x hx y hy) (on_inc j s (hE hx) (hE hy)))
      omega
    · rw [entries_map] at hE
      exact hkc.trans ((Finset.card_le_card hE).trans Finset.card_image_le)
  · rintro ⟨rfl, hs⟩
    refine ⟨_, Finset.Subset.refl _, ?_, fun _ hx _ hy => on_inc i s hx hy⟩
    have hr : Function.LeftInverse (proj G i) (inc G i) := fun x =>
      DFunLike.congr_fun (retract i) x
    rwa [entries_map, Finset.card_image_of_injective _ hr.injective]

/-- At least `k` distinct vertices in the original group. -/
def count (k : ℕ) (s : Slat G) : Prop := k ≤ (entries s).card

theorem cut_inc (P : Slat (G × G) → Prop) [DecidablePred P] (i j : Fin 3) (hk : 2 ≤ k) (z : Chain G) :
    ((push (inc G j) z).filter P).filter (large i k) =
      if i = j then push (inc G j) ((z.filter (fun s => P (s.map (inc G j)))).filter (count k))
        else 0 := by
  have hr : Function.LeftInverse (proj G j) (inc G j) := fun x =>
    DFunLike.congr_fun (retract j) x
  ext t
  by_cases ht : ∃ s : Slat G, t = s.map (inc G j)
  · obtain ⟨s, rfl⟩ := ht
    rw [Finsupp.filter_apply, Finsupp.filter_apply, exact_entry _ _ hr, large_inc i j hk]
    by_cases h : i = j
    · rw [ite_eq_left h, exact_entry _ _ hr, Finsupp.filter_apply, Finsupp.filter_apply]
      by_cases hs : k ≤ (entries s).card <;> simp [h, count, hs]
    · simp [h]
  · have no (u : Chain G) : push (inc G j) u t = 0 := by
      by_contra hn
      have hs : t ∈ (u.mapDomain (Slat.map (inc G j))).support :=
        Finsupp.mem_support_iff.mpr hn
      obtain ⟨s, _, hst⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
      exact ht ⟨s, hst.symm⟩
    rw [Finsupp.filter_apply, Finsupp.filter_apply, no]
    split_ifs <;> simp only [no, Finsupp.zero_apply]

private theorem project {z : Chain G} {a : Chain (G × G)} {i : Fin 3}
    (P : Slat (G × G) → Prop) [DecidablePred P]
    (ea : bd a =
      (push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z).filter P)
    (hk : 2 ≤ k) (hg : ∀ s ∈ a.support, large i k s → large i (k+1) s) :
    bd (push (proj G i) (a.filter (large i k))) =
      if i = 0 then (z.filter (fun s => P (s.map (inc G i)))).filter (count k)
      else -((z.filter (fun s => P (s.map (inc G i)))).filter (count k)) := by
  change bd a = (push (inc G 0) z - push (inc G 1) z - push (inc G 2) z).filter P at ea
  rw [bd_push, cut_bd hg, ea, Finsupp.filter_sub P, Finsupp.filter_sub P,
    Finsupp.filter_sub, Finsupp.filter_sub,
    cut_inc P i 0 hk, cut_inc P i 1 hk, cut_inc P i 2 hk]
  fin_cases i <;> simp [push_push, retract, push_id]

/-- Cut a single witness piece. Its boundary may be restricted to an
arbitrary predicate on faces. Only the chosen color survives the cut. -/
theorem reduce_piece {z : Chain G} {a : Chain (G × G)} {i : Fin 3}
    (P : Slat (G × G) → Prop) [DecidablePred P] (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a =
      (push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z).filter P)
    (hk : 2 ≤ k) (hg : ∀ s ∈ a.support, large i k s → large i (k+1) s) :
    ∃ v ∈ Graded G (d+1), v.support.card ≤ a.support.card ∧
      bd v = (z.filter (fun s => P (s.map (inc G i)))).filter (count k) := by
  let w := push (proj G i) (a.filter (large i k))
  have hsub : (a.filter (large i k)).support ⊆ a.support := by
    rw [Finsupp.support_filter]
    exact Finset.filter_subset _ _
  have hw : w ∈ Graded G (d+1) :=
    push_graded _ ((Finsupp.mem_supported _ _).mpr
      (fun _ hs => (Finsupp.mem_supported _ _).mp ha (hsub hs)))
  have wc : w.support.card ≤ a.support.card :=
    (Cone.map_bound (Slat.map (proj G i)) _).trans (Finset.card_le_card hsub)
  let v := if i = 0 then w else -w
  have hv : v ∈ Graded G (d+1) ∧ v.support.card ≤ a.support.card := by
    unfold v
    split
    · exact ⟨hw, wc⟩
    · exact ⟨(Graded G _).neg_mem hw, by rwa [Finsupp.support_neg]⟩
  refine ⟨v, hv.1, hv.2, ?_⟩
  have hb : bd w = _ := project P ea hk hg
  unfold v
  split <;> simp_all only [map_neg, ite_true, ite_false, neg_neg]

/-- A missing coset size yields a filling modulo terms with a repeated
vertex. The residual chain is supported inside the original support. -/
theorem reduce_of_gap {z : Chain G} {a : Chain (G × G)}
    (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hc : Gap d a) :
    ∃ v ∈ Graded G (d+1), v.support.card ≤ a.support.card ∧
      ∃ u : Chain G, u.support ⊆ z.support ∧ (∀ s ∈ u.support, (entries s).card ≤ d) ∧
        bd v = z - u := by
  obtain ⟨i, k, hk, hk', hg⟩ := hc
  have he : bd a =
      (push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z).filter
        (fun _ => True) := by
    rw [← ea, (Finsupp.filter_eq_self_iff _ _).mpr (fun _ _ => trivial)]
  obtain ⟨v, hv, hc', ev⟩ := reduce_piece (fun _ => True) ha he hk hg
  rw [(Finsupp.filter_eq_self_iff (fun _ => True) _).mpr (fun _ _ => trivial)] at ev
  refine ⟨v, hv, hc', z.filter (fun s => ¬ count k s), ?_, ?_, ?_⟩
  · rw [Finsupp.support_filter]
    exact Finset.filter_subset _ _
  · intro s hs
    rw [Finsupp.support_filter] at hs
    have h : ¬ k ≤ (entries s).card := (Finset.mem_filter.mp hs).2
    omega
  · rw [ev, eq_sub_iff_add_eq, Finsupp.filter_add_filter_not]

/-- Complete a filling modulo terms with a repeated vertex. -/
theorem fill_of_reduction {z v u : Chain G} {m : ℕ} (hz : z ∈ Cycle G d)
    (hv : v ∈ Graded G (d+1)) (hc' : v.support.card ≤ m)
    (hu : u.support ⊆ z.support) (hr : ∀ s ∈ u.support, (entries s).card ≤ d)
    (he : bd v = z - u) :
    ∃ y ∈ Graded G (d+1), bd y = z ∧
      y.support.card ≤ m + z.support.card * Degenerate.price d := by
  have hcycle : u ∈ Cycle G d := by
    refine ⟨(Finsupp.mem_supported _ _).mpr
      (fun _ hs => (Finsupp.mem_supported _ _).mp hz.1 (hu hs)), ?_⟩
    have h := congrArg bd he
    rw [bd_bd, map_sub, hz.2, zero_sub, eq_neg_iff_add_eq_zero, zero_add] at h
    exact h
  obtain ⟨w, hw, ew, cw⟩ := Degenerate.fill hcycle hr
  refine ⟨v+w, (Graded G _).add_mem hv hw, ?_, ?_⟩
  · rw [map_add, he, ew, sub_add_cancel]
  · exact (Finset.card_le_card Finsupp.support_add).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hc' (cw.trans (Nat.mul_le_mul_right _ (Finset.card_le_card hu)))))

/-- A missing coset size suffices at arbitrary witness support and in
every degree. The bound is linear in the two input supports. -/
theorem fill_of_gap {z : Chain G} {a : Chain (G × G)}
    (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hc : Gap d a) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧
      v.support.card ≤ a.support.card + z.support.card * Degenerate.price d := by
  obtain ⟨v, hv, hc', u, hu, hr, he⟩ := reduce_of_gap ha ea hc
  exact fill_of_reduction hz hv hc' hu hr he

/-- A witness with fewer than `3*q` terms fills the part of the target
above some threshold between `q+2` and `2*q+1` distinct vertices. The
remaining chain uses only original terms with a repeated vertex. -/
theorem reduce {z : Chain G} {a : Chain (G × G)}
    (ha : a ∈ Graded (G × G) (2*q+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hc : a.support.card < 3*q) :
    ∃ v ∈ Graded G (2*q+1), v.support.card ≤ a.support.card ∧
      ∃ u : Chain G, u.support ⊆ z.support ∧ (∀ s ∈ u.support, (entries s).card ≤ 2*q) ∧
        bd v = z - u :=
  reduce_of_gap ha ea (gap_of_small ha hc)

/-- In degree `2*q`, fewer than `3*q` terms in the diagonal witness
give a uniform filling over the original group. No exterior data are needed. -/
theorem fill {z : Chain G} {a : Chain (G × G)}
    (hz : z ∈ Cycle G (2*q)) (ha : a ∈ Graded (G × G) (2*q+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hc : a.support.card < 3*q) :
    ∃ v ∈ Graded G (2*q+1), bd v = z ∧
      v.support.card ≤ a.support.card + z.support.card * Degenerate.price (2*q) :=
  fill_of_gap hz ha ea (gap_of_small ha hc)

#print axioms mem_entries
#print axioms entries_map
#print axioms entries_le
#print axioms retract
#print axioms same_mul
#print axioms meet
#print axioms translate
#print axioms face_up
#print axioms face_down
#print axioms unique_direction
#print axioms smaller
#print axioms gap_of_small
#print axioms on_inc
#print axioms large_inc
#print axioms cut_inc
#print axioms reduce_piece
#print axioms reduce_of_gap
#print axioms fill_of_reduction
#print axioms fill_of_gap
#print axioms reduce
#print axioms fill

end SixPoint.Diagonal

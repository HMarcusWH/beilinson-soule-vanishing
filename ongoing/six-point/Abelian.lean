import WeightProof.Abelian
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Uniform rational fillings for witnessed primitives in abelian groups

Lift a sequence of bounded-support inputs to a direct product. Each lift
has its own rational coefficients, but all the lifts use the same finite
set of simplices. Pass to an infinite subproduct on which all coordinates
induce the same identifications among the finitely many rows of the two
input equations. Then every input lifts to a primitive there. Vanishing
and finite-dimensional linear algebra give one common set of filling
simplices. Projection can only decrease support.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open scoped Classical

namespace WeightProof.AbelianGrowth

variable {G H K : Type} {d m : ℕ}

abbrev On (T : Finset (Slat G)) :=
  Finsupp.supported ℚ ℚ (T : Set (Slat G))

theorem image_on (L : Chain G →ₗ[ℚ] Chain H) (T : Finset (Slat G)) :
    ∃ U : Finset (Slat H), ∀ z ∈ On T, L z ∈ On U := by
  refine ⟨T.biUnion (fun s => (L (one s)).support), fun _ hz => by_support L hz ?_⟩
  intro s hs
  exact (Finsupp.mem_supported _ _).mpr fun _ ht => Finset.mem_biUnion.mpr ⟨s, hs, ht⟩

/-- All the boundaries on a fixed finite set of simplices admit fillings
on one finite set. This step works for every group, in every degree. -/
theorem finite_fillings [Group G] (d : ℕ) (T : Finset (Slat G)) :
    ∃ U : Finset (Slat G), ∀ z ∈ Boundary G d, z.support ⊆ T →
      ∃ u ∈ Graded G (d + 1), bd u = z ∧ u.support ⊆ U := by
  let V := Boundary G d ⊓ On T
  have : FiniteDimensional ℚ (On T) := by
    unfold On
    rw [Finsupp.supported_eq_span_single]
    exact FiniteDimensional.span_of_finite ℚ (T.finite_toSet.image _)
  have incl : V ≤ On T := inf_le_right
  have : FiniteDimensional ℚ V :=
    FiniteDimensional.of_injective _ (Submodule.inclusion_injective incl)
  obtain ⟨S, hS⟩ := Submodule.FG.of_finite (N := V)
  have hb (s : S) : ∃ u ∈ Graded G (d + 1), bd u = s.val := by
    have hs : s.val ∈ V := hS ▸ Submodule.subset_span s.prop
    exact hs.1
  choose u hu eu using hb
  let U := Finset.univ.biUnion (fun s => (u s).support)
  have le : V ≤ (Graded G (d + 1) ⊓ On U).map bd := by
    rw [← hS, Submodule.span_le]
    intro s hs
    let i : S := ⟨s, hs⟩
    refine ⟨u i, ⟨hu i, (Finsupp.mem_supported _ _).mpr ?_⟩, eu i⟩
    exact fun _ ht => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩
  refine ⟨U, ?_⟩
  intro z hz hT
  obtain ⟨v, ⟨hv, hv'⟩, ev⟩ := le (show z ∈ V from ⟨hz, (Finsupp.mem_supported _ _).mpr hT⟩)
  exact ⟨v, hv, ev, (Finsupp.mem_supported _ _).mp hv'⟩

private def fallback (G : Type) [One G] : ℕ → Slat G
  | 0 => .tip 1
  | d + 1 => .add 1 (fallback G d)

private theorem fallback_len (G : Type) [One G] (d : ℕ) : (fallback G d).len = d := by
  induction d <;> simp [fallback, len, *]

variable {I : Type} {A : I → Type} [∀ i, Group (A i)] [Group G]

private theorem lift_slat (p : ∀ i, G →* A i)
    (surj : ∀ a : ∀ i, A i, ∃ g : G, ∀ i, p i g = a i)
    (s : ∀ i, Slat (A i)) (hs : ∀ i, (s i).len = d) :
    ∃ t : Slat G, t.len = d ∧ ∀ i, t.map (p i) = s i := by
  obtain ⟨g, hg⟩ := surj fun i => (s i).head
  induction d generalizing s g with
  | zero =>
    refine ⟨.tip g, rfl, fun i => ?_⟩
    rw [Slat.map, hg]
    have h := hs i
    cases e : s i with
    | tip => rfl
    | add => simp [e, len] at h
  | succ d ih =>
    have step (i : I) : ∃ b : Slat (A i), b.len = d ∧ s i = .add (s i).head b := by
      have h := hs i
      cases e : s i with
      | tip => simp [e, len] at h
      | add a b => exact ⟨b, by simpa [e, len] using h, rfl⟩
    choose b hb eb using step
    obtain ⟨g', hg'⟩ := surj fun i => (b i).head
    obtain ⟨t, ht, et⟩ := ih b hb g' hg'
    refine ⟨.add g t, by rw [len, ht], fun i => ?_⟩
    rw [Slat.map, hg, et]
    exact (eb i).symm

theorem lift_family (p : ∀ i, G →* A i)
    (surj : ∀ a : ∀ i, A i, ∃ g : G, ∀ i, p i g = a i)
    (z : ∀ i, Chain (A i)) (hz : ∀ i, z i ∈ Graded (A i) d)
    (hm : ∀ i, (z i).support.card ≤ m) :
    ∃ (T : Finset (Slat G)) (Z : I → Chain G),
      ∀ i, Z i ∈ Graded G d ∧ Z i ∈ On T ∧ push (p i) (Z i) = z i := by
  have emb (i : I) : Nonempty (↥(z i).support ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm i)
  let e (i : I) := (emb i).some
  let s (j : Fin m) (i : I) := Function.extend (e i) Subtype.val
    (fun _ => fallback (A i) d) j
  have se (i : I) (x : (z i).support) : s (e i x) i = x.val :=
    (e i).injective.extend_apply _ _ _
  have hs (j : Fin m) (i : I) : (s j i).len = d := by
    by_cases h : ∃ x, e i x = j
    · obtain ⟨x, rfl⟩ := h
      rw [se]
      exact ((Finsupp.mem_supported _ _).mp (hz i) x.prop).1
    unfold s
    rw [Function.extend_apply' _ _ _ h, fallback_len]
  choose t ht et using fun j => lift_slat p surj (s j) (hs j)
  let T := Finset.univ.image fun j => (t j).core
  let Z (i : I) : Chain G := ∑ x : (z i).support, z i x.val • one (t (e i x)).core
  refine ⟨T, Z, fun i => ⟨?_, ?_, ?_⟩⟩
  · exact (Graded G d).sum_mem fun x _ => (Graded G d).smul_mem _ <|
      Finsupp.single_mem_supported _ _ ⟨(len_core _).trans (ht _), head_core _⟩
  · exact (On T).sum_mem fun x _ => (On T).smul_mem _ <|
      Finsupp.single_mem_supported _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (e i x)))
  · unfold Z
    rw [map_sum]
    refine Eq.trans ?_ (expand (z i)).symm
    rw [← Finset.sum_coe_sort (z i).support]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, push_one, map_core, et, se,
      core_of_head ((Finsupp.mem_supported _ _).mp (hz i) x.prop).2]

theorem slat_ext [Nonempty I] (p : ∀ i, G →* A i)
    (sep : ∀ x y, (∀ i, p i x = p i y) → x = y)
    (s t : Slat G) (eq : ∀ i, s.map (p i) = t.map (p i)) : s = t := by
  induction s generalizing t with
  | tip a =>
    cases t with
    | tip b => exact congrArg tip (sep _ _ fun i => tip.inj (eq i))
    | add => cases eq (Classical.arbitrary I)
  | add a s ih =>
    cases t with
    | tip => cases eq (Classical.arbitrary I)
    | add b t =>
      exact congrArg₂ add (sep _ _ fun i => (add.inj (eq i)).1)
        (ih _ fun i => (add.inj (eq i)).2)

def pattern [Group H] (T : Finset (Slat G)) (p : G →* H) (s t : T) : Prop :=
  s.val.map p = t.val.map p

/-- If all coincidences on a finite set of rows persist, every chain
on these rows that vanishes after the first projection still vanishes
after the second. The coefficients can be arbitrary rationals. -/
theorem push_zero_of_pattern [Group H] [Group K] (p : G →* K) (q : G →* H)
    (T : Finset (Slat G)) (eq : ∀ s t, pattern T p s t → pattern T q s t)
    (z : Chain G) (hz : z ∈ On T) (h : push p z = 0) : push q z = 0 := by
  let f := Slat.map p
  let g := Slat.map q
  let r (y : Slat K) := if hy : ∃ t : T, f t = y then g hy.choose else .tip 1
  have fact : Finsupp.mapDomain g z = Finsupp.mapDomain (r ∘ f) z := by
    refine Finsupp.mapDomain_congr fun s hs => ?_
    let t : T := ⟨s, (Finsupp.mem_supported _ _).mp hz hs⟩
    have e : ∃ x : T, f x = f s := ⟨t, rfl⟩
    rw [Function.comp_apply, show r (f s) = g e.choose from dite_eq_left e]
    exact eq t e.choose e.choose_spec.symm
  change Finsupp.mapDomain f z = 0 at h
  change Finsupp.mapDomain g z = 0
  rw [fact, Finsupp.mapDomain_comp, h, Finsupp.mapDomain_zero]

/-- Coincidences at a single coordinate persist on the subproduct.
Factor the row map on the finite support through that coordinate. -/
private theorem transfer [Group H] [Nonempty I] (q : G →* H) (p : ∀ i, H →* A i)
    (sep : ∀ x y, (∀ i, p i x = p i y) → x = y)
    (i : I) (T : Finset (Slat G))
    (same : ∀ j, pattern T ((p i).comp q) = pattern T ((p j).comp q))
    (z : Chain G) (hz : z ∈ On T) (h : push ((p i).comp q) z = 0) :
    push q z = 0 := by
  refine push_zero_of_pattern _ _ T ?_ z hz h
  intro s t he
  unfold pattern
  apply slat_ext p sep
  intro j
  rw [map_map, map_map]
  change pattern T ((p j).comp q) s t
  rw [← same]
  exact he

def reduced (G : Type) [Group G] : Chain G →ₗ[ℚ] Chain (G × G) :=
  push (diag G) - push (MonoidHom.inl G G) - push (MonoidHom.inr G G)

theorem push_reduced [Group H] (f : G →* H) (z : Chain G) :
    push (f.prodMap f) (reduced G z) = reduced H (push f z) := by
  have l : (f.prodMap f).comp (MonoidHom.inl G G) = (MonoidHom.inl H H).comp f :=
    MonoidHom.ext fun _ => Prod.ext rfl (map_one f)
  have r : (f.prodMap f).comp (MonoidHom.inr G G) = (MonoidHom.inr H H).comp f :=
    MonoidHom.ext fun _ => Prod.ext (map_one f) rfl
  have e : (f.prodMap f).comp (diag G) = (diag H).comp f := rfl
  simp only [reduced, LinearMap.sub_apply, map_sub, push_push, l, r, e]

theorem push_cost [Group H] (f : G →* H) (z : Chain G) :
    (push f z).support.card ≤ z.support.card :=
  (Finset.card_le_card (Finsupp.mapDomain_support (f := Slat.map f))).trans
    Finset.card_image_le

/-- The diagonal input equations lift simultaneously on an infinite
subproduct. The support bound on the lifted cycles is a single *set*,
which is stronger than a bound on each cardinality. -/
theorem lift_subproduct (A : ℕ → Type) [∀ i, Group (A i)]
    (z : ∀ i, Chain (A i)) (a : ∀ i, Chain (A i × A i))
    (hz : ∀ i, z i ∈ Cycle (A i) d)
    (ha : ∀ i, a i ∈ Graded (A i × A i) (d + 1))
    (eq : ∀ i, bd (a i) = push (diag (A i)) (z i) -
      push (MonoidHom.inl (A i) (A i)) (z i) - push (MonoidHom.inr (A i) (A i)) (z i))
    (mz : ∀ i, (z i).support.card ≤ m) (ma : ∀ i, (a i).support.card ≤ m) :
    ∃ (S : Set ℕ) (_ : S.Infinite) (T : Finset (Slat (∀ i : S, A i))),
      ∀ i : S, ∃ Z ∈ Primitive (∀ j : S, A j) d, Z.support ⊆ T ∧
        push (Pi.evalMonoidHom (fun j : S => A j) i) Z = z i := by
  let P := ∀ i, A i
  let p (i : ℕ) : P →* A i := Pi.evalMonoidHom A i
  let b (i : ℕ) := (p i).prodMap (p i)
  obtain ⟨T, Z, hZ⟩ := lift_family p (fun x => ⟨x, fun _ => rfl⟩) z (fun i => (hz i).1) mz
  obtain ⟨U, W, hW⟩ := lift_family b
    (fun x => ⟨(fun i => (x i).1, fun i => (x i).2), fun _ => rfl⟩) a ha ma
  obtain ⟨D, hD⟩ := image_on bd T
  obtain ⟨E, hE⟩ := image_on bd U
  obtain ⟨F, hF⟩ := image_on (reduced P) T
  let R := E ∪ F
  have hw (i : ℕ) : bd (W i) - reduced P (Z i) ∈ On R := by
    refine (On R).sub_mem ?_ ?_
    · have l : On E ≤ On R := Finsupp.supported_mono Finset.subset_union_left
      exact l (hE _ (hW i).2.1)
    · have r : On F ≤ On R := Finsupp.supported_mono Finset.subset_union_right
      exact r (hF _ (hZ i).2.1)
  let color (i : ℕ) := (pattern D (p i), pattern R (b i))
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber color
  let S := color ⁻¹' {c}
  let H := ∀ i : S, A i
  let q : P →* H := MonoidHom.pi fun i : S => p i
  let r (i : S) : H →* A i := Pi.evalMonoidHom (fun j : S => A j) i
  let q₂ := q.prodMap q
  let r₂ (i : S) := (r i).prodMap (r i)
  have he (i j : S) : color i = color j := (show color i = c from i.prop).trans
    (show color j = c from j.prop).symm
  obtain ⟨V, hV⟩ := image_on (push q) T
  refine ⟨S, Set.infinite_coe_iff.mp hc, V, fun i =>
    ⟨push q (Z i), ?_, (Finsupp.mem_supported _ _).mp (hV _ (hZ i).2.1), ?_⟩⟩
  · have cycle : bd (push q (Z i)) = 0 := by
      rw [bd_push]
      refine transfer q r (fun _ _ h => funext h) i D (fun j => congrArg Prod.fst (he i j))
        _ (hD _ (hZ i).2.1) ?_
      change push (p i) (bd (Z i)) = 0
      rw [← bd_push, (hZ i).2.2]
      exact (hz i).2
    have sep (x y : H × H) (h : ∀ j, r₂ j x = r₂ j y) : x = y :=
      Prod.ext (funext fun j => congrArg Prod.fst (h j)) (funext fun j => congrArg Prod.snd (h j))
    have rel := transfer q₂ r₂ sep i R (fun j => congrArg Prod.snd (he i j)) _ (hw i)
    have h : push (b i) (bd (W i) - reduced P (Z i)) = 0 := by
      unfold b
      rw [map_sub, ← bd_push, push_reduced, (hZ i).2.2, (hW i).2.2, sub_eq_zero]
      exact eq i
    have e := rel h
    unfold q₂ at e
    rw [map_sub, ← bd_push, push_reduced, sub_eq_zero] at e
    exact mem_primitive.mpr ⟨⟨push_graded q (hZ i).1, cycle⟩,
      ⟨_, push_graded q₂ (hW i).1, e⟩⟩
  · rw [push_push]
    exact (hZ i).2.2

/-- For a sequence of groups, vanishing on infinite subproducts precludes
a sequence of witnesses whose minimum support grows beyond its index. -/
theorem subproduct_bound (A : ℕ → Type) [∀ i, Group (A i)]
    (vanish : ∀ (S : Set ℕ), S.Infinite → ∀ x : Prim (∀ i : S, A i) d, x = 0)
    (z : ∀ i, Chain (A i)) (a : ∀ i, Chain (A i × A i))
    (hz : ∀ i, z i ∈ Cycle (A i) d)
    (ha : ∀ i, a i ∈ Graded (A i × A i) (d + 1))
    (eq : ∀ i, bd (a i) = push (diag (A i)) (z i) -
      push (MonoidHom.inl (A i) (A i)) (z i) - push (MonoidHom.inr (A i) (A i)) (z i))
    (mz : ∀ i, (z i).support.card ≤ m) (ma : ∀ i, (a i).support.card ≤ m) :
    ∃ B : ℕ, ∀ b : ℕ, ∃ i > b, ∃ u ∈ Graded (A i) (d + 1),
      bd u = z i ∧ u.support.card ≤ B := by
  obtain ⟨S, hS, T, hT⟩ := lift_subproduct A z a hz ha eq mz ma
  obtain ⟨U, hU⟩ := finite_fillings d T
  refine ⟨U.card, fun b => ?_⟩
  obtain ⟨i, hi, hbi⟩ := hS.exists_gt b
  let j : S := ⟨i, hi⟩
  let p := Pi.evalMonoidHom (fun k : S => A k) j
  obtain ⟨Z, hZ, ht, h⟩ := hT j
  have hb : Z ∈ Boundary (∀ k : S, A k) d :=
    (pcl_zero d ⟨Z, hZ⟩).mp (vanish S hS _)
  obtain ⟨u, hu, eu, hsub⟩ := hU Z hb ht
  refine ⟨i, hbi, push p u, push_graded p hu, ?_,
    (push_cost p u).trans (Finset.card_le_card hsub)⟩
  rw [bd_push, eu]
  exact h

/-- Uniform rational support for arbitrary abelian inputs in degree at least
two. Neither the order of the group nor the rational coefficients are bounded. -/
theorem uniform (d m : ℕ) (hd : 2 ≤ d) :
    ∃ B : ℕ, ∀ (A : Type) [CommGroup A] (z : Chain A) (a : Chain (A × A)),
      z ∈ Cycle A d → a ∈ Graded (A × A) (d + 1) →
      bd a = push (diag A) z - push (MonoidHom.inl A A) z - push (MonoidHom.inr A A) z →
      z.support.card ≤ m → a.support.card ≤ m →
      ∃ u ∈ Graded A (d + 1), bd u = z ∧ u.support.card ≤ B := by
  by_contra! h
  choose A inst z a hz ha eq mz ma bad using h
  obtain ⟨B, hB⟩ := subproduct_bound A (fun _ _ => abelian_zero hd) z a hz ha eq mz ma
  obtain ⟨i, hi, u, hu, eu, hc⟩ := hB B
  exact (bad i u hu eu).not_ge (hc.trans hi.le)

/-- The same bound works after mapping into an arbitrary group, for
instance under inclusion of an abelian subgroup into a general linear group. -/
theorem uniform_image (d m : ℕ) (hd : 2 ≤ d) :
    ∃ B : ℕ, ∀ (A G : Type) [CommGroup A] [Group G] (f : A →* G)
      (z : Chain A) (a : Chain (A × A)),
      z ∈ Cycle A d → a ∈ Graded (A × A) (d + 1) →
      bd a = push (diag A) z - push (MonoidHom.inl A A) z - push (MonoidHom.inr A A) z →
      z.support.card ≤ m → a.support.card ≤ m →
      ∃ u ∈ Graded G (d + 1), bd u = push f z ∧ u.support.card ≤ B := by
  obtain ⟨B, hB⟩ := uniform d m hd
  refine ⟨B, ?_⟩
  intro A G _ _ f z a hz ha eq mz ma
  obtain ⟨u, hu, eu, h⟩ := hB A z a hz ha eq mz ma
  refine ⟨push f u, push_graded f hu, ?_, (push_cost f u).trans h⟩
  rw [bd_push, eu]

#print axioms image_on
#print axioms finite_fillings
#print axioms lift_family
#print axioms slat_ext
#print axioms push_zero_of_pattern
#print axioms push_reduced
#print axioms push_cost
#print axioms lift_subproduct
#print axioms subproduct_bound
#print axioms uniform
#print axioms uniform_image

end WeightProof.AbelianGrowth

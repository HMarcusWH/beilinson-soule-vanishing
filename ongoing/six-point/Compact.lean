import Restriction
import PatternTransfer
import Residue
import WitnessTransfer
import Closed

/-!
The uniform bound is equivalent to an ordinary boundary statement from
ultraproducts of finite fields to the corresponding ultraproducts of their
algebraic closures. All coefficients remain in ℚ. The only ultraproducts
here are of the matrix entry fields.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open Filter SixPoint.Elimination
open scoped Classical

namespace WeightProof.Compact

open AbelianGrowth PatternTransfer Growth

local notation "UF" => Filter.hyperfilter ℕ
local notation "𝓤" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {d w : ℕ}

/-- The converse to the common-support transfer, for a single target.
The rational coefficients of the output need not agree across coordinates.
After the collision pattern is fixed, one good coordinate suffices. -/
theorem reflect_fill {G K : Type} [Group G] [Group K] {A : ℕ → Type}
    [∀ i, Group (A i)] (q : G →* K) (p : ∀ i, G →* A i)
    (h : ∀ x y, q x = q y ↔ ∀ᶠ i in 𝓤, p i x = p i y)
    (surj : ∀ a : ∀ i, A i, ∃ g : G, ∀ i, p i g = a i)
    (z : Chain G) {B : ℕ} (hf : ∀ᶠ i in 𝓤, Filled d B (push (p i) z)) :
    push q z ∈ Boundary K d := by
  have all (i : ℕ) : ∃ v ∈ Graded (A i) (d+1), v.support.card ≤ B ∧
      (Filled d B (push (p i) z) → bd v = push (p i) z) := by
    by_cases hw : Filled d B (push (p i) z)
    · obtain ⟨v, hv, he, hc⟩ := hw
      exact ⟨v, hv, hc, fun _ => he⟩
    exact ⟨0, zero_mem _, by simp, fun ht => (hw ht).elim⟩
  choose v hv hc he using all
  obtain ⟨T, V, hV⟩ := lift_family p surj v hv hc
  obtain ⟨D, hD⟩ := image_on bd T
  have l : On D ≤ On (D ∪ z.support) := Finsupp.supported_mono Finset.subset_union_left
  have r : z ∈ On (D ∪ z.support) :=
    (Finsupp.mem_supported _ _).mpr Finset.subset_union_right
  obtain ⟨i, hi, hfill⟩ := ((eventually_push q p h (D ∪ z.support)).and hf).exists
  obtain ⟨h₁, h₂, h₃⟩ := hV i
  have hc' := (hi _ ((On _).sub_mem (l (hD _ h₂)) r)).mpr (by
    rw [map_sub, ← bd_push, h₃, he i hfill, sub_self])
  rw [map_sub, ← bd_push, sub_eq_zero] at hc'
  exact ⟨_, push_graded _ h₁, hc'⟩

abbrev Ev (F : ℕ → Type) [∀ i, Field (F i)] (r i : ℕ) :=
  SquareGL.map (Pi.evalRingHom F i) r

abbrev QuotientMap (F : ℕ → Type) [∀ i, Field (F i)] (r : ℕ) :=
  SquareGL.map (Residue.φ F UF) r

abbrev Closures (F : ℕ → Type) [∀ i, Field (F i)] (i : ℕ) := AlgebraicClosure (F i)

def toClosures (F : ℕ → Type) [∀ i, Field (F i)] :=
  RingHom.pi fun i => (algebraMap (F i) (Closures F i)).comp (Pi.evalRingHom F i)

def embedding (F : ℕ → Type) [∀ i, Field (F i)] :=
  Residue.map F (Closures F) UF (fun i => algebraMap (F i) (Closures F i))

/-- The extension is taken coordinate by coordinate before quotienting. -/
def ResidueTest (u : d ≤ wedgeRank d) (w : ℕ) : Prop :=
  ∀ (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, Finite (F i)]
    (z : Chain (SquareGL (Residue.K F UF) d)) a b, Test u w z a b →
      push (SquareGL.map (embedding F) d) z ∈ Boundary (SquareGL (Residue.K (Closures F) UF) d) d

variable (F : ℕ → Type) [∀ i, Field (F i)]

theorem ev_push (i : ℕ) (z : Chain (SquareGL (∀ i, F i) d)) :
    push (Ev (Closures F) d i) (push (SquareGL.map (toClosures F) d) z) =
      push (inc (F i) d) (push (Ev F d i) z) := by
  rw [push_push, push_push]
  rfl

theorem residue_push (z : Chain (SquareGL (∀ i, F i) d)) :
    push (QuotientMap (Closures F) d) (push (SquareGL.map (toClosures F) d) z) =
      push (SquareGL.map (embedding F) d) (push (QuotientMap F d) z) := by
  rw [push_push, push_push]
  rfl

theorem glue_pair (a : ∀ i, SquareGL (F i) d × SquareGL (F i) d) :
    ∃ g, ∀ i, ((Ev F d i).prodMap (Ev F d i)) g = a i := by
  obtain ⟨x, hx⟩ := Residue.glue F d (fun i => (a i).1)
  obtain ⟨y, hy⟩ := Residue.glue F d (fun i => (a i).2)
  exact ⟨(x, y), fun i => Prod.ext (hx i) (hy i)⟩

theorem onto_pair :
    Function.Surjective ((QuotientMap F d).prodMap (QuotientMap F d)) := by
  intro a
  obtain ⟨x, hx⟩ := Residue.map_surjective F UF d a.1
  obtain ⟨y, hy⟩ := Residue.map_surjective F UF d a.2
  exact ⟨(x, y), Prod.ext hx hy⟩

theorem lift_one {G K : Type} [Group G] [Group K] (q : G →* K)
    (hq : Function.Surjective q) {x : Chain K} (hx : x ∈ Graded K d) :
    ∃ y ∈ Graded G d, push q y = x := by
  obtain ⟨_, h⟩ := lift_support q hq d x.support
  obtain ⟨y, hy, _, e⟩ := h x hx (Finset.Subset.refl _)
  exact ⟨y, hy, e⟩

private theorem check_bound (T : Finset (Slat (SquareGL (∀ i, F i) d))) :
    ∃ B, ∀ᶠ i in 𝓤, ∀ z ∈ On T,
      push (SquareGL.map (embedding F) d) (push (QuotientMap F d) z) ∈
        Boundary (SquareGL (Residue.K (Closures F) UF) d) d →
      Filled d B (push (inc (F i) d) (push (Ev F d i) z)) := by
  obtain ⟨S, hS⟩ := image_on (push (SquareGL.map (toClosures F) d)) T
  obtain ⟨B, hB⟩ := eventually_fill UF (QuotientMap (Closures F) d)
    (Ev (Closures F) d) (Residue.map_eq_iff (Closures F) UF d)
    (Residue.map_surjective (Closures F) UF d) d S
  refine ⟨B, hB.mono fun i hi z hz hb => ?_⟩
  rw [← residue_push] at hb
  rw [← ev_push]
  exact hi _ (hS z hz) hb

variable {F} {u : d ≤ wedgeRank d}

/-- A uniform support bound is sufficient to fill in the ultraproduct.
No bound on the rational coefficients has been used. -/
theorem residue_of_uniform (h : Uniform u w) : ResidueTest u w := by
  intro F inst fin z a b hw
  obtain ⟨Z, hz, rfl⟩ := lift_one _ (Residue.map_surjective F UF _) hw.1
  obtain ⟨A, ha, rfl⟩ := lift_one _ (onto_pair F) hw.2.1
  obtain ⟨B, hb, rfl⟩ := lift_one _ (Residue.map_surjective F UF _) hw.2.2.1
  obtain ⟨k, hk⟩ := h (Z.support.card + A.support.card + B.support.card)
  rw [← residue_push]
  refine reflect_fill (QuotientMap (Closures F) d) (Ev (Closures F) d)
    (Residue.map_eq_iff (Closures F) UF d) (Residue.glue (Closures F) d) _ (B := k) ?_
  refine (WitnessTransfer.eventually_test F u w Z.support A.support B.support).mono ?_
  intro i hi
  rw [ev_push]
  have self {G : Type} (x : Chain G) : x ∈ On x.support :=
    (Finsupp.mem_supported _ _).mpr (Set.Subset.refl _)
  have he := (hi Z (self Z) A (self A) B (self B) hz ha hb).mp hw
  exact hk _ _ _ _ he (Nat.add_le_add (Nat.add_le_add (push_cost _ _) (push_cost _ _))
    (push_cost _ _))

/-- The difficult quantifier exchange. Lift all inputs in a sequence
to three fixed finite sets of simplices. The common support of the
fillings then transfers to an ultrafilter-large set of coordinates. -/
theorem uniform_of_residue (h : ResidueTest u w) : Uniform u w := by
  intro m
  by_contra! hbad
  choose F inst fin z a b hw hm bad using hbad
  obtain ⟨T, Z, hZ⟩ := lift_family (Ev F d) (Residue.glue F d)
    z (fun i => (hw i).1) (m := m) (fun i => by have := hm i; omega)
  obtain ⟨S, A, hA⟩ := lift_family (fun i => (Ev F d i).prodMap (Ev F d i)) (glue_pair F)
    a (fun i => (hw i).2.1) (m := m) (fun i => by have := hm i; omega)
  obtain ⟨R, B, hB⟩ := lift_family (Ev F (wedgeRank d)) (Residue.glue F _)
    b (fun i => (hw i).2.2.1) (m := m) (fun i => by have := hm i; omega)
  obtain ⟨k, hk⟩ := check_bound F T
  have large : ∀ᶠ i in 𝓤, k ≤ i := (eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨i, hi, hi', hki⟩ := ((WitnessTransfer.eventually_test F u w T S R).and
    (hk.and large)).exists
  obtain ⟨hz, tz, ez⟩ := hZ i
  obtain ⟨ha, ta, ea⟩ := hA i
  obtain ⟨hb, tb, eb⟩ := hB i
  have e := hi _ tz _ ta _ tb hz ha hb
  have ht := e.mpr (by rw [ez, ea, eb]; exact hw i)
  obtain ⟨v, hv, ev, hc⟩ := hi' _ tz (h F _ _ _ ht)
  rw [ez] at ev
  exact bad i ⟨v, hv, ev, hc.trans hki⟩

theorem uniform_iff_residue (u : d ≤ wedgeRank d) (w : ℕ) :
    Uniform u w ↔ ResidueTest u w :=
  ⟨residue_of_uniform, uniform_of_residue⟩

/-- Every counterexample to uniform growth gives an ordinary witnessed
nonboundary over an algebraically closed field, at the same two ranks. -/
theorem uniform_of_closed (h : ∀ (k : Type) [Field k] [IsAlgClosed k],
    Qualitative u w k) : Uniform u w := by
  apply uniform_of_residue
  intro F inst fin z a b hw
  let _ := Closed.closed (Closures F) UF
  exact h _ _ _ _ (Restriction.push_test (embedding F) hw)

#print axioms reflect_fill
#print axioms ev_push
#print axioms residue_push
#print axioms glue_pair
#print axioms onto_pair
#print axioms lift_one
#print axioms residue_of_uniform
#print axioms uniform_of_residue
#print axioms uniform_iff_residue
#print axioms uniform_of_closed

end WeightProof.Compact

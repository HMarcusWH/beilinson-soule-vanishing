import Stages
import Compact
import Approximation

/-!
A finite-field equivalence for the whole stable primitive statement.
Output rank and support are bounded in terms of the two input ranks,
degree, weight and support budget. Output matrices stay over the input
field. The proof uses no homological stability or residue comparison.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open Filter PolyRep SixPoint.Elimination
open scoped Classical

namespace WeightProof.StableBounds

open Compact Stages StablePencil WitnessTransfer AbelianGrowth PatternTransfer
local notation "UF" => Filter.hyperfilter ℕ
local notation "𝓤" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {F : Type} [Field F] {w d r n m : ℕ} {u : r ≤ n} {v : wedgeRank r ≤ n}

/-- Stable nullity on a finite support is detected at a common rank,
even as the rational coefficients vary. -/
theorem common_rank (d : ℕ) (T : Finset (Slat (SquareGL F r))) :
    ∃ (s : ℕ) (h : r ≤ s), ∀ z ∈ On T, z ∈ stableKernel F d r →
      push (SquareGL.pad F h) z ∈ Boundary _ d := by
  let V := stableKernel F d r ⊓ On T
  have : FiniteDimensional ℚ (On T) := by
    unfold On
    rw [Finsupp.supported_eq_span_single]
    exact FiniteDimensional.span_of_finite ℚ (T.finite_toSet.image _)
  have incl : V ≤ On T := inf_le_right
  have : FiniteDimensional ℚ V :=
    FiniteDimensional.of_injective _ (Submodule.inclusion_injective incl)
  obtain ⟨S, hS⟩ := Submodule.FG.of_finite (N := V)
  have hb (x : S) : ∃ (s : ℕ) (h : r ≤ s), push (SquareGL.pad F h) x.val ∈ Boundary _ d := by
    have hx : x.val ∈ V := hS ▸ Submodule.subset_span x.prop
    obtain ⟨y,hy,e⟩ := hx.1
    rw [← e]
    exact (kernel_iff y.prop).mp ⟨y,hy,rfl⟩
  choose s hs hbound using hb
  let R := r + Finset.univ.sup s
  have hr : r ≤ R := Nat.le_add_right ..
  have le : V ≤ (Boundary _ d).comap (push (SquareGL.pad F hr)) := by
    rw [← hS, Submodule.span_le]
    intro t ht
    let x : S := ⟨t,ht⟩
    have hi : s x ≤ R := (Finset.le_sup (f := s) (Finset.mem_univ x)).trans (Nat.le_add_left ..)
    have h := push_boundary (SquareGL.pad F hi) (hbound x)
    rw [push_push, SquareGL.pad_comp_pad] at h
    exact h
  exact ⟨R,hr,fun _ hz he => le ⟨he,hz⟩⟩

private theorem higher {s t B C : ℕ} (p : r ≤ s) (q : s ≤ t)
    {z : Chain (SquareGL F r)} (h : Filled d B (push (SquareGL.pad F p) z))
    (hc : B ≤ C) : Filled d C (push (SquareGL.pad F (p.trans q)) z) := by
  obtain ⟨y,hy,e,k⟩ := h
  refine ⟨push (SquareGL.pad F q) y, push_graded _ hy, ?_, (push_cost ..).trans (k.trans hc)⟩
  rw [bd_push, e, push_push, SquareGL.pad_comp_pad]

/-- Same input field, arbitrary characteristic and rational coefficients. -/
def Uniform (d : ℕ) (u : r ≤ n) (v : wedgeRank r ≤ n) (w m : ℕ) : Prop :=
  ∃ (s : ℕ) (p : r ≤ s) (B : ℕ), ∀ (F : Type) [Field F] z a b,
    AtRank d u v w z a b → z.support.card + a.support.card + b.support.card ≤ m →
      Filled d B (push (SquareGL.pad F p) z)

/-- The strong direction of compactness. Neither the output rank
nor a support bound needs to be supplied by the vanishing theorem. -/
theorem uniform (h : ∀ (K : Type) [Field K], Clears K w d r)
    (u : r ≤ n) (v : wedgeRank r ≤ n) (m : ℕ) : Uniform d u v w m := by
  by_contra hn
  unfold Uniform at hn
  push Not at hn
  choose F inst z a b hw hm bad using fun i => hn (r+i) (Nat.le_add_right ..) i
  obtain ⟨T, Z, hZ⟩ := lift_family (Ev F r) (Residue.glue F r)
    z (fun i => (hw i).1) (m := m) (fun i => by have := hm i; omega)
  obtain ⟨A, Y, hY⟩ := lift_family (fun i => (Ev F r i).prodMap (Ev F r i)) (glue_pair F)
    a (fun i => (hw i).2.1) (m := m) (fun i => by have := hm i; omega)
  obtain ⟨B, X, hX⟩ := lift_family (Ev F n) (Residue.glue F n)
    b (fun i => (hw i).2.2.1) (m := m) (fun i => by have := hm i; omega)
  obtain ⟨U,hU⟩ := image_on (push (QuotientMap F r)) T
  obtain ⟨s,p,hp⟩ := common_rank d U
  obtain ⟨V,hV⟩ := image_on (push (SquareGL.pad (∀ i, F i) p)) T
  obtain ⟨k,hk⟩ := eventually_fill UF (QuotientMap F s) (Ev F s)
    (Residue.map_eq_iff F UF s) (Residue.map_surjective F UF s) d V
  have large : ∀ᶠ i in 𝓤, max s k ≤ i :=
    (eventually_ge_atTop _).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨i,hi,hfill,hki⟩ := ((eventually_rank F d u v w T A B).and (hk.and large)).exists
  obtain ⟨hz,tz,ez⟩ := hZ i
  obtain ⟨ha,ta,ea⟩ := hY i
  obtain ⟨hb,tb,eb⟩ := hX i
  have ht := (hi _ tz _ ta _ tb hz ha hb).mpr (by rw [ez,ea,eb]; exact hw i)
  have he := hp _ (hU _ tz) (h _ _ _ _ _ _ _ ht)
  rw [push_push, ← Change.padding, ← push_push] at he
  obtain ⟨y,hy,e,k'⟩ := hfill _ (hV _ tz) he
  change bd y = push (SquareGL.map (Pi.evalRingHom F i) s)
    (push (SquareGL.pad (∀ i, F i) p) (Z i)) at e
  rw [push_push, Change.padding, ← push_push, ez] at e
  exact bad i (higher p (by omega : s ≤ r+i) ⟨y,hy,e,k'⟩ (by omega))

/-- Only integral circuits over finite fields are needed. Both rank and
support are bounded independently of the field. The output may be
defined over the algebraic closure. -/
def FiniteCircuits (d : ℕ) (u : r ≤ n) (v : wedgeRank r ≤ n) (w m : ℕ) : Prop :=
  ∃ (s : ℕ) (p : r ≤ s) (B : ℕ), ∀ (F : Type) [Field F] [Finite F] z a b,
    Generator m d (liftWedge F v) (SquareGL.pad F u) ((r : ℤ) - 2^w) (z,a,b) →
      Filled d B (push (Growth.inc F s) (push (SquareGL.pad F p) z))

theorem restrict (h : Uniform d u v w m) : FiniteCircuits d u v w m := by
  obtain ⟨s,p,B,hB⟩ := h
  refine ⟨s,p,B,fun F _ _ z a b hx => ?_⟩
  obtain ⟨y,hy,e,hk⟩ := hB F z a b hx.1 hx.2.1
  refine ⟨push (Growth.inc F s) y, push_graded _ hy, ?_, (push_cost ..).trans hk⟩
  rw [bd_push, e]

theorem residue (h : ∀ (n : ℕ) (u : r ≤ n) (v : wedgeRank r ≤ n) (m : ℕ),
      FiniteCircuits d u v w m)
    (A : ℕ → Type) [∀ i, Field (A i)] [∀ i, Finite (A i)] :
    Clears (Residue.K A UF) w d r := by
  intro n u v z a b hw
  obtain ⟨Z,hz,rfl⟩ := lift_one _ (Residue.map_surjective A UF _) hw.1
  obtain ⟨Y,ha,rfl⟩ := lift_one _ (onto_pair A) hw.2.1
  obtain ⟨X,hb,rfl⟩ := lift_one _ (Residue.map_surjective A UF _) hw.2.2.1
  let m := Z.support.card + Y.support.card + X.support.card
  obtain ⟨s,p,B,hB⟩ := h n u v m
  let K := Residue.K (Closures A) UF
  let f := embedding A
  let _ := f.toAlgebra
  let y : Primitive (SquareGL (Residue.K A UF) r) d := ⟨_,primitive hw⟩
  apply (mem_kernel y.prop).mpr
  apply (Certificates.fits_iff (Integral.object _ d) y).mp
  apply Specialization.reflect_fits (A := K)
  suffices hh : push (QuotientMap (Closures A) s)
      (push (SquareGL.map (toClosures A) s) (push (SquareGL.pad (∀ i, A i) p) Z)) ∈
        Boundary _ d by
    refine ⟨s,p,?_⟩
    rw [residue_push, push_push (QuotientMap A s), Change.padding, ← push_push,
      push_push, Change.padding, ← push_push] at hh
    exact hh
  refine reflect_fill (QuotientMap (Closures A) s) (Ev (Closures A) s)
    (Residue.map_eq_iff (Closures A) UF s) (Residue.glue (Closures A) s) _ (B := m*B) ?_
  refine (eventually_rank A d u v w Z.support Y.support X.support).mono ?_
  intro i hi
  have self {G : Type} (x : Chain G) : x ∈ On x.support :=
    (Finsupp.mem_supported _ _).mpr (Set.Subset.refl _)
  have he := (hi Z (self Z) Y (self Y) X (self X) hz ha hb).mp hw
  rw [ev_push, push_push (Ev A s i), Change.padding, ← push_push, push_push]
  refine circuit_bound _ _ _ _ (fun x y t hx hs hm hc => ?_) he
    (Nat.add_le_add (Nat.add_le_add (push_cost _ _) (push_cost _ _)) (push_cost _ _))
  rw [← push_push]
  exact hB _ x y t ⟨hx,hs,hm,hc⟩

def FiniteTest : Prop :=
  ∀ w d r, 0 < w → 2*(w+1) ≤ d → Large w d r →
    ∀ (n : ℕ) (u : r ≤ n) (v : wedgeRank r ≤ n) m, FiniteCircuits d u v w m

def EveryField : Prop :=
  ∀ w d r, 0 < w → 2*(w+1) ≤ d → Large w d r →
    ∀ (n : ℕ) (u : r ≤ n) (v : wedgeRank r ≤ n) m, Uniform d u v w m

theorem of_finite (h : FiniteTest) : BeilinsonSoule := by
  apply weights_ge_two_iff.mpr
  intro F inst q d hq hd
  cases q with
  | zero => omega
  | succ w =>
    apply (Bounded.generated_iff _ _).mp _ F
    intro k _ hk
    let _ := Restriction.generated_countable hk
    obtain ⟨A,fields,fin,⟨f⟩⟩ := Approximation.embeds k
    let _ := f.toAlgebra
    apply Specialization.reflects k (Residue.K A UF)
    exact vanishes_iff.mpr (fun r hr => residue (h w d r (by omega) hd hr) A)

/-- A support and rank bound over the input field, in all characteristics. -/
theorem every_iff : BeilinsonSoule ↔ EveryField := by
  refine ⟨fun h w d r _ hd _ n u v m => ?_, fun h => of_finite ?_⟩
  · exact uniform (fun F _ => clears (h F _ _ (by omega) hd) r) u v m
  · exact fun w d r hw hd hr n u v m => restrict (h w d r hw hd hr n u v m)

/-- This equivalence has no additional hypotheses. It concerns the
repository's full stable primitive statement, with all degrees. -/
theorem finite_iff : BeilinsonSoule ↔ FiniteTest :=
  ⟨fun h w d r hw hd hr n u v m => restrict (every_iff.mp h w d r hw hd hr n u v m), of_finite⟩

#print axioms common_rank
#print axioms uniform
#print axioms restrict
#print axioms residue
#print axioms of_finite
#print axioms every_iff
#print axioms finite_iff

end WeightProof.StableBounds

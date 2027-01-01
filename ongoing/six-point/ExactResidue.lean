import ExactBounds

/-!
Reflect bounded finite-field fillings. One rank for z and one
exterior rank suffice for every budget over every finite field.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open Filter PolyRep SixPoint.Elimination
open scoped Classical

namespace WeightProof.ExactBounds

open Compact Stages StablePencil WitnessTransfer AbelianGrowth PatternTransfer
local notation "UF" => Filter.hyperfilter ℕ
local notation "𝓤" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {F : Type} [Field F] {w d r n m : ℕ} {u : r ≤ n} {v : wedgeRank r ≤ n}


theorem residue (hd : 0 < d) (hr : d < r) (h : ∀ m, FiniteCircuits d u v w m)
    (A : ℕ → Type) [∀ i, Field (A i)] [∀ i, Finite (A i)] :
    Vanishes (Residue.K A UF) (w+1) d := by
  apply (exact_test _ hd hr u v w).mpr
  intro z a b hw
  obtain ⟨Z,hz,rfl⟩ := lift_one _ (Residue.map_surjective A UF _) hw.1
  obtain ⟨Y,ha,rfl⟩ := lift_one _ (onto_pair A) hw.2.1
  obtain ⟨X,hb,rfl⟩ := lift_one _ (Residue.map_surjective A UF _) hw.2.2.1
  let m := Z.support.card + Y.support.card + X.support.card
  obtain ⟨B,hB⟩ := h m
  let K := Residue.K (Closures A) UF
  let f := embedding A
  let _ := f.toAlgebra
  let y : Primitive (SquareGL (Residue.K A UF) r) d := ⟨_,primitive hw⟩
  rcases finite_or_infinite (Residue.K A UF) with hfin|hinf
  · have := hfin
    let _ := Fintype.ofFinite (SquareGL (Residue.K A UF) r)
    exact finite_boundary hd y.property.1
  apply (Frame.primitive_boundary hd hr (primitive hw)).mp
  apply (mem_kernel y.prop).mpr
  apply (Certificates.fits_iff (Integral.object _ d) y).mp
  apply Specialization.reflect_fits (A := K)
  suffices hh : push (QuotientMap (Closures A) r)
      (push (SquareGL.map (toClosures A) r) Z) ∈ Boundary _ d by
    refine ⟨r,le_rfl,?_⟩
    rw [residue_push] at hh
    change push (SquareGL.pad K (le_refl r)) _ ∈ Boundary _ d
    rw [SquareGL.pad_refl,push_id]
    exact hh
  refine reflect_fill (QuotientMap (Closures A) r) (Ev (Closures A) r)
    (Residue.map_eq_iff (Closures A) UF r) (Residue.glue (Closures A) r) _ (B := m*B) ?_
  refine (eventually_rank A d u v w Z.support Y.support X.support).mono ?_
  intro i hi
  have self {G : Type} (x : Chain G) : x ∈ On x.support :=
    (Finsupp.mem_supported _ _).mpr (Set.Subset.refl _)
  have he := (hi Z (self Z) Y (self Y) X (self X) hz ha hb).mp hw
  rw [ev_push]
  refine circuit_bound _ _ _ _ (fun x y t hx hs hm hc => ?_) he
    (Nat.add_le_add (Nat.add_le_add (push_cost _ _) (push_cost _ _)) (push_cost _ _))
  exact hB _ x y t ⟨hx,hs,hm,hc⟩

theorem finite_at (hd : 0 < d) (hr : d < r) (u : r ≤ n) (v : wedgeRank r ≤ n)
    (w : ℕ) :
    (∀ (F : Type) [Field F], Vanishes F (w+1) d) ↔
      ∀ m, FiniteCircuits d u v w m := by
  refine ⟨fun h m => restrict (uniform hd hr h u v m),?_⟩
  intro h F inst
  apply (Bounded.generated_iff _ _).mp _ F
  intro k _ hk
  let _ := Restriction.generated_countable hk
  obtain ⟨A,fields,fin,⟨f⟩⟩ := Approximation.embeds k
  let _ := f.toAlgebra
  apply Specialization.reflects k (Residue.K A UF)
  exact residue hd hr h A

def Test : Prop :=
  ∀ w d, 0 < w → 2*(w+1) ≤ d → ∀ m, FiniteCircuits d
    (le_max_left (d+1) (wedgeRank (d+1))) (le_max_right _ _) w m

theorem all_iff : BeilinsonSoule ↔ Test := by
  constructor
  · intro h w d hw hd
    exact (finite_at (by omega) (Nat.lt_succ_self d) _ _ w).mp
      (fun F _ => h _ _ _ (by omega) hd)
  intro h
  apply weights_ge_two_iff.mpr
  intro F inst q d hq hd
  cases q with
  | zero => omega
  | succ w =>
    exact (finite_at (by omega) (Nat.lt_succ_self d) _ _ w).mpr
      (h w d (by omega) hd) F

#print axioms residue
#print axioms finite_at
#print axioms all_iff

end WeightProof.ExactBounds

import FrameEndpoint
import StableBounds

/-!
The finite-field route only needs a support bound. Both input ranks
are prescribed and the filling stays in the first rank.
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


theorem exact_test (F : Type) [Field F] (hd : 0 < d) (hr : d < r)
    (u : r ≤ n) (v : wedgeRank r ≤ n) (w : ℕ) :
    Vanishes F (w+1) d ↔
      ∀ (z : Chain (SquareGL F r)) a b, AtRank d u v w z a b → z ∈ Boundary _ d := by
  rcases finite_or_infinite F with hf|hf
  · have := hf
    let _ := Fintype.ofFinite (SquareGL F r)
    exact ⟨fun _ _ _ _ ht => finite_boundary hd (primitive ht).1,
      fun _ => finite_vanishes _ _ _ hd⟩
  exact Frame.closed_test hd hr u v w

def Uniform (d : ℕ) (u : r ≤ n) (v : wedgeRank r ≤ n) (w m : ℕ) : Prop :=
  ∃ B, ∀ (F : Type) [Field F] z a b,
    AtRank d u v w z a b → z.support.card + a.support.card + b.support.card ≤ m →
      Filled d B (z : Chain (SquareGL F r))

theorem uniform (hd : 0 < d) (hr : d < r)
    (h : ∀ (K : Type) [Field K], Vanishes K (w+1) d)
    (u : r ≤ n) (v : wedgeRank r ≤ n) (m : ℕ) : Uniform d u v w m := by
  by_contra hn
  unfold Uniform at hn
  push Not at hn
  choose F inst z a b hw hm bad using hn
  obtain ⟨T, Z, hZ⟩ := lift_family (Ev F r) (Residue.glue F r)
    z (fun i => (hw i).1) (m := m) (fun i => by have := hm i; omega)
  obtain ⟨A, Y, hY⟩ := lift_family (fun i => (Ev F r i).prodMap (Ev F r i)) (glue_pair F)
    a (fun i => (hw i).2.1) (m := m) (fun i => by have := hm i; omega)
  obtain ⟨B, X, hX⟩ := lift_family (Ev F n) (Residue.glue F n)
    b (fun i => (hw i).2.2.1) (m := m) (fun i => by have := hm i; omega)
  obtain ⟨k,hk⟩ := eventually_fill UF (QuotientMap F r) (Ev F r)
    (Residue.map_eq_iff F UF r) (Residue.map_surjective F UF r) d T
  have large : ∀ᶠ i in 𝓤, k ≤ i :=
    (eventually_ge_atTop _).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨i,hi,hfill,hki⟩ := ((eventually_rank F d u v w T A B).and (hk.and large)).exists
  obtain ⟨hz,tz,ez⟩ := hZ i
  obtain ⟨ha,ta,ea⟩ := hY i
  obtain ⟨hb,tb,eb⟩ := hX i
  have ht := (hi _ tz _ ta _ tb hz ha hb).mpr (by rw [ez,ea,eb]; exact hw i)
  have he := (exact_test _ hd hr u v w).mp (h _) _ _ _ ht
  obtain ⟨y,hy,e,hk'⟩ := hfill _ tz he
  rw [ez] at e
  exact bad i ⟨y,hy,e,hk'.trans hki⟩

def FiniteCircuits (d : ℕ) (u : r ≤ n) (v : wedgeRank r ≤ n) (w m : ℕ) : Prop :=
  ∃ B, ∀ (F : Type) [Field F] [Finite F] z a b,
    Generator m d (liftWedge F v) (SquareGL.pad F u) ((r : ℤ) - 2^w) (z,a,b) →
      Filled d B (push (Growth.inc F r) z)

theorem restrict (h : Uniform d u v w m) : FiniteCircuits d u v w m := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,fun F _ _ z a b hx => ?_⟩
  obtain ⟨y,hy,e,hk⟩ := hB F z a b hx.1 hx.2.1
  refine ⟨push (Growth.inc F r) y, push_graded _ hy, ?_, (push_cost ..).trans hk⟩
  rw [bd_push,e]

#print axioms exact_test
#print axioms uniform
#print axioms restrict

end WeightProof.ExactBounds

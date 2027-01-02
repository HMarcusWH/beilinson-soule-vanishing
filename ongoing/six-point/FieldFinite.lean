import FieldNewton
import FieldClosure

/-!
Equivalent finite-field tests with one input rank per degree. All inputs are ordinary determinant-one cycles.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.FieldTest

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}


open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

open WeightProof.Newton


open Filter SixPoint.Elimination PatternTransfer AbelianGrowth Compact
local notation "UF" => Filter.hyperfilter ℕ
local notation "𝓤" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {R S : Type} [CommRing R] [CommRing S]

def Checks (B : ∀ {r n}, Test r n → ℕ → ℕ → Prop) : Prop :=
  (∀ m, B square 4 m) ∧
  (∀ w d, 2 ≤ w → 2*w ≤ d → 5 ≤ d → ∀ m, B (newton (d-1) d w) d m)

theorem four_iff : (∀ (F : Type) [Field F], Vanishes F 2 4) ↔
    ∀ m, Limited square 4 m := by
  constructor
  · intro h m
    exact limited (uniform (fun F _ => square_solves (h F)) m)
  intro h
  exact (Specialization.closure_iff _ _).mpr fun k _ hk =>
    (square_iff _).mpr (solve_generated (by decide) h k hk)

theorem all_uniform (h : BeilinsonSoule) : Checks Uniform := by
  constructor
  · exact uniform fun F _ => square_solves (h F 2 4 (by decide) (by decide))
  intro w d hw hd _ m
  exact uniform (fun F _ => newton_solves (by omega) (by omega) (h F w d (by omega) hd)) m

theorem finite_only (h : Checks Uniform) : Checks FiniteCost := by
  have narrow {r n d m : ℕ} {T : Test r n} (ht : Uniform T d m) : FiniteCost T d m := by
    obtain ⟨k,hk⟩ := ht
    exact ⟨k,fun F _ _ => hk F⟩
  exact ⟨fun m => narrow (h.1 m),fun w d hw hd hl m => narrow (h.2 w d hw hd hl m)⟩

theorem finite_limited {T : Test r n} (h : FiniteCost T d m) : Limited T d m := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun F _ _ x hx hc => ?_⟩
  obtain ⟨y,hy,he,hs⟩ := hk F x hx hc.1
  exact ⟨_,push_graded (Growth.inc F n) hy,by rw [bd_push,he],(push_cost ..).trans hs⟩

theorem circuits_only (h : Checks FiniteCost) : Checks Limited :=
  ⟨fun m => finite_limited (h.1 m),
    fun w d hw hd hl m => finite_limited (h.2 w d hw hd hl m)⟩

theorem field (h : Checks Limited) (k : Type) [Field k] (hk : Bounded.Generated k)
    (w : ℕ) : ∀ d, 0 < w → 2*w ≤ d → Vanishes (AlgebraicClosure k) w d := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro d hw hd
    by_cases hw' : 2 ≤ w
    · by_cases hl : 5 ≤ d
      · exact special_rank hw' hd (fun i p hi hil hp => ih i hil p hi hp)
          (solve_generated (by omega) (h.2 w d hw' hd hl) _ hk)
      obtain ⟨rfl,rfl⟩ : d = 4 ∧ w = 2 := by omega
      exact four_iff.mpr h.1 _
    have h1 : w = 1 := by omega
    subst w
    exact weight_one_field _ _ hd

theorem all_iff : BeilinsonSoule ↔ Checks Limited := by
  refine ⟨fun h => circuits_only (finite_only (all_uniform h)),?_⟩
  intro h F inst w d hw hd
  exact (Specialization.closure_iff _ _).mpr (fun k _ hk => field h k hk w d hw hd) F

theorem exact_iff : BeilinsonSoule ↔ Checks FiniteCost :=
  ⟨fun h => finite_only (all_uniform h),fun h => all_iff.mpr (circuits_only h)⟩

theorem uniform_iff : BeilinsonSoule ↔ Checks Uniform :=
  ⟨all_uniform,fun h => exact_iff.mpr (finite_only h)⟩

#print axioms four_iff
#print axioms all_uniform
#print axioms finite_only
#print axioms finite_limited
#print axioms circuits_only
#print axioms field
#print axioms all_iff
#print axioms exact_iff
#print axioms uniform_iff

end WeightProof.FieldTest

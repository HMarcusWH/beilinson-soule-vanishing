import TwinRecognition
import Mathlib.Algebra.Field.ZMod

/-!
One exchange test per characteristic. The characteristic-zero constants are kept as a separate formal obligation.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Twin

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


open WeightProof.FieldTest

variable {E K : Type} [Field E] [Field K] {T : Test r n}

abbrev Qbar := AlgebraicClosure ℚ
abbrev Pbar (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

def Check (T : Test r n) (d : ℕ) : Prop :=
  Solves T Qbar d ∧ Exchange T Qbar d ∧ ∀ p : ℕ, ∀ [Fact p.Prime], Exchange T (Pbar p) d

theorem of_all_fields (h : ∀ (L : Type) [Field L], Solves T L d) : Check T d :=
  ⟨h _,gives_exchange (h _),fun _ _ => gives_exchange (h _)⟩

theorem arithmetic (F : Type) [Field F] [IsAlgClosed F] [Countable F]
    (h : Check T d)
    (hp : ∀ p : ℕ, ∀ [Fact p.Prime], Solves T (Pbar p) d) : Solves T F d := by
  obtain ⟨p,hc⟩ := CharP.exists F
  have : CharP F p := hc
  rcases CharP.char_is_prime_or_zero F p with hl | rfl
  · have : Fact p.Prime := ⟨hl⟩
    let _ := (ZMod.castHom (dvd_refl p) F).toAlgebra
    exact covered (IsAlgClosed.lift : Pbar p →ₐ[ZMod p] F).toRingHom (hp p) (h.2.2 p)
  · have : CharZero F := CharP.charP_to_charZero F
    exact covered (IsAlgClosed.lift : Qbar →ₐ[ℚ] F).toRingHom h.1 h.2.1

theorem ground_square (p : ℕ) [Fact p.Prime] : Solves square (Pbar p) 4 :=
  square_solves (Bounded.algebraic (ZMod p) _ _ _ (by decide))

theorem ground_newton (p : ℕ) [Fact p.Prime] (hd : 0 < d) (hn : 2 ≤ n) :
    Solves (newton n d w) (Pbar p) d :=
  newton_solves hd hn (Bounded.algebraic (ZMod p) _ _ _ hd)

theorem four_iff : (∀ (F : Type) [Field F], Vanishes F 2 4) ↔ Check square 4 := by
  refine ⟨fun h => of_all_fields fun F _ => square_solves (h F),?_⟩
  intro h
  apply (Specialization.closure_iff _ _).mpr
  intro k inst hk
  let _ := Restriction.generated_countable hk
  let _ := Specialize.countable_closure k
  exact (square_iff _).mpr (arithmetic _ h ground_square)

def All : Prop :=
  Check square 4 ∧
  ∀ w d, 2 ≤ w → 2*w ≤ d → 5 ≤ d → Check (newton (d-1) d w) d

theorem vanishes (h : All) (k : Type) [Field k] (hk : Bounded.Generated k)
    (w : ℕ) : ∀ d, 0 < w → 2*w ≤ d → Vanishes (AlgebraicClosure k) w d := by
  let _ := Restriction.generated_countable hk
  let _ := Specialize.countable_closure k
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro d hw hd
    by_cases hw' : 2 ≤ w
    · by_cases hl : 5 ≤ d
      · exact special_rank hw' hd (fun i p hi hil hp => ih i hil p hi hp)
          (arithmetic _ (h.2 w d hw' hd hl) (fun p _ => ground_newton p (by omega) (by omega)))
      obtain ⟨rfl,rfl⟩ : d = 4 ∧ w = 2 := by omega
      exact four_iff.mpr h.1 _
    have h1 : w = 1 := by omega
    subst w
    exact weight_one_field _ _ hd

theorem all_iff : BeilinsonSoule ↔ All := by
  constructor
  · intro h
    refine ⟨four_iff.mp (fun F _ => h F 2 4 (by decide) (by decide)),?_⟩
    intro w d hw hd _
    exact of_all_fields fun F _ =>
      newton_solves (by omega) (by omega) (h F w d (by omega) hd)
  intro h F inst w d hw hd
  exact (Specialization.closure_iff _ _).mpr (fun k _ hk => vanishes h k hk w d hw hd) F

#print axioms of_all_fields
#print axioms arithmetic
#print axioms ground_square
#print axioms ground_newton
#print axioms four_iff
#print axioms vanishes
#print axioms all_iff

end WeightProof.Twin

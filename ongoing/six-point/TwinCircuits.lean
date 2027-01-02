import TwinOdd

/-!
The difference of two conjugate copies of a single integral circuit suffices. The input field and the involution do not depend on support, degree or weight.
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

open scoped TensorProduct
attribute [local instance] starAlg
attribute [local instance] domain

def AlternatingTest (T : Test r n) (F : Type) [Field F] (d : ℕ) : Prop :=
  ∀ m x, x ∈ Cycle (special (Star F) r) d → IntegralCircuit d m x →
    T.out _ (skew x) ∈ Boundary _ d

theorem odd_circuit (h : Odd T F d) : AlternatingTest T F d :=
  fun _ _ hx _ => h _ (skew_cycle hx) (skew_sign _)

theorem exchange_circuit (hd : 0 < d) (h : AlternatingTest T F d) : Exchange T F d := by
  let L : Chain (special (Star F) r) →ₗ[ℚ] Chain (SquareGL (Star (Star F)) n) :=
    (push (SquareGL.map (left F) n) - push (SquareGL.map (right F) n)).comp (T.out _)
  let W := (Boundary _ d).comap L
  intro x hx
  by_contra hn
  obtain ⟨z,hz,hn,_,hc⟩ := circuit_inside hd hx (W := W) hn
  apply hn
  change diff (T.out _ z) ∈ Boundary _ d
  rw [← skew_out]
  exact push_boundary _ (h _ _ hz hc)

def Compare (T : Test r n) (d : ℕ) : Prop :=
  Solves T Qbar d ∧ AlternatingTest T Qbar d ∧
  ∀ p : ℕ, ∀ [Fact p.Prime], AlternatingTest T (Pbar p) d

theorem compare_all (h : ∀ (L : Type) [Field L], Solves T L d) : Compare T d :=
  ⟨h _,fun _ _ hx _ => h _ _ (skew_cycle hx),
    fun _ _ _ _ hx _ => h _ _ (skew_cycle hx)⟩

theorem of_compare (hd : 0 < d) (h : Compare T d) : Check T d :=
  ⟨h.1,exchange_circuit hd h.2.1,fun p _ => exchange_circuit hd (h.2.2 p)⟩

theorem four_compare : (∀ (F : Type) [Field F], Vanishes F 2 4) ↔ Compare square 4 :=
  ⟨fun h => compare_all fun F _ => square_solves (h F),
   fun h => four_iff.mpr (of_compare (by decide) h)⟩

def Remaining : Prop :=
  Compare square 4 ∧
  ∀ w d, 2 ≤ w → 2*w ≤ d → 5 ≤ d → Compare (newton (d-1) d w) d

theorem circuits_iff : BeilinsonSoule ↔ Remaining := by
  constructor
  · intro h
    refine ⟨four_compare.mp (fun F _ => h F 2 4 (by decide) (by decide)),?_⟩
    intro w d hw hd _
    exact compare_all fun F _ =>
      newton_solves (by omega) (by omega) (h F w d (by omega) hd)
  intro h
  exact all_iff.mpr ⟨of_compare (by decide) h.1,
    fun w d hw hd hl => of_compare (by omega) (h.2 w d hw hd hl)⟩

#print axioms odd_circuit
#print axioms exchange_circuit
#print axioms compare_all
#print axioms of_compare
#print axioms four_compare
#print axioms circuits_iff

end WeightProof.Twin

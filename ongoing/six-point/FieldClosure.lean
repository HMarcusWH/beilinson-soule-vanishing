import FieldCircuit
import Specialize

/-!
Reflect bounded finite-field fillings along an embedding of a countable algebraic closure. No bound on extension degrees enters the argument.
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

variable {T : Test r n}

theorem extend (hd : 0 < d) (h : ∀ m, Limited T d m)
    (A : ℕ → Type) [∀ i, Field (A i)] [∀ i, Finite (A i)]
    (x : Chain (special (Residue.K A UF) r)) (hx : x ∈ Cycle _ d) :
    push (SquareGL.map (embedding A) n) (T.out _ x) ∈ Boundary _ d := by
  obtain ⟨X,hX,rfl⟩ := lift_one _ (onto A r) hx.1
  obtain ⟨k,hk⟩ := h X.support.card
  rw [reduceAt,← T.commute,← residue_push]
  refine reflect_fill (QuotientMap (Closures A) n) (Ev (Closures A) n)
    (Residue.map_eq_iff (Closures A) UF n) (Residue.glue (Closures A) n) _
    (B := X.support.card*k) ?_
  refine (cycles A d r X.support).mono ?_
  intro i hi
  rw [ev_push,Ev,T.commute]
  refine integral hd ((push (Growth.inc (A i) n)).comp (T.out (A i))) (hk (A i)) ?_
    (push_cost (sampleAt A r i) X)
  exact (hi _ ((Finsupp.mem_supported _ _).mpr (Set.Subset.refl _)) hX).mp hx

theorem solve_closure (hd : 0 < d) (h : ∀ m, Limited T d m)
    (F : Type) [Field F] [IsAlgClosed F] [Countable F] : Solves T F d := by
  obtain ⟨A,fields,fin,⟨a⟩⟩ := Approximation.embeds F
  intro x hx
  apply Specialize.boundary ((embedding A).comp a)
  have he := extend hd h A _ (push_cycle (change a r) hx)
  rw [← T.commute,push_push] at he
  exact he

theorem solve_generated (hd : 0 < d) (h : ∀ m, Limited T d m)
    (k : Type) [Field k] (hk : Bounded.Generated k) :
    Solves T (AlgebraicClosure k) d := by
  let _ := Restriction.generated_countable hk
  let _ := Specialize.countable_closure k
  exact solve_closure hd h _

#print axioms extend
#print axioms solve_closure
#print axioms solve_generated

end WeightProof.FieldTest

import SpreadAvoid
import SpreadSteps

/-!
A single surviving exchange defect supplies an infinite sequence of arbitrarily expensive pivots, on reindexings of one lifted chain.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Spread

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

open WeightProof.Twin

def Out (T : Test r n) (x : Chain (special (ℕ → F) r)) (i : ℕ) : Chain (SquareGL F n) :=
  push (Ev (seq F) n i) (T.out _ x)

def Valid (d : ℕ) (x : Chain (special (ℕ → F) r)) (i : ℕ) :=
  push (sampleAt (seq F) r i) x ∈ Cycle _ d

theorem select {x : Chain (special (Twin.Star F) r)} (hx : x ∈ Cycle _ d)
    (hn : diff (T.out _ x) ∉ Boundary _ d) :
    ∃ X ∈ Graded (special (ℕ → F) r) d, X.support.card ≤ x.support.card ∧
    ∃ f : ℕ → ℕ, ∃ D, (∀ i, Valid d X (f i)) ∧ Escapes d (Out T X ∘ f) D := by
  obtain ⟨X,hX,eX,cX⟩ := lift_small _ (onto (seq F) r) hx.1
  refine ⟨X,hX,cX,steps (P := Valid d X) _ ?_⟩
  have he : push (QuotientMap (seq F) n) (T.out _ X) = T.out _ x := by
    rw [QuotientMap,T.commute]
    exact congrArg (T.out _) eX
  rw [← he] at hn
  intro k D
  obtain ⟨i,hi,hy⟩ := ((cycles (seq F) d r X.support).and (avoid _ hn k D)).exists
  exact ⟨i,(hi _ ((Finsupp.mem_supported _ _).mpr (Set.Subset.refl _)) hX).mp (eX.symm ▸ hx),hy⟩

def takeAt (F : Type) [Field F] (f : ℕ → ℕ) : (ℕ → F) →+* (ℕ → F) :=
  RingHom.pi fun i => Pi.evalRingHom (seq F) (f i)

def rearrange (x : Chain (special (ℕ → F) r)) (f : ℕ → ℕ) :=
  push (change (takeAt F f) r) x

theorem valid_rearrange {x : Chain (special (ℕ → F) r)} (f : ℕ → ℕ)
    (hi : ∀ i, Valid d x (f i)) (i : ℕ) : Valid d (rearrange x f) i := by
  rw [Valid,rearrange,push_push]
  exact hi i

theorem out_rearrange (x : Chain (special (ℕ → F) r)) (f : ℕ → ℕ) (i : ℕ) :
    Out T (rearrange x f) i = Out T x (f i) := by
  rw [Out,rearrange,← T.commute,push_push]
  rfl

theorem valid_limit {x : Chain (special (ℕ → F) r)} (hx : x ∈ Graded _ d)
    (hi : ∀ i, Valid d x i) : push (reduceAt (seq F) r) x ∈ Cycle _ d := by
  obtain ⟨i,he⟩ := (cycles (seq F) d r x.support).exists
  exact (he _ ((Finsupp.mem_supported _ _).mpr (Set.Subset.refl _)) hx).mpr (hi i)

#print axioms select
#print axioms valid_rearrange
#print axioms out_rearrange
#print axioms valid_limit

end WeightProof.Spread

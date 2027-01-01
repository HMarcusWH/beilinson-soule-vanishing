import TwinField

/-!
Left and right images of a chain in the double ultrapower.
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

def diff (z : Chain (SquareGL (Star F) n)) :=
  push (SquareGL.map (left F) n) z - push (SquareGL.map (right F) n) z

def inside (F : Type) [Field F] : (ℕ → F) →+* (ℕ → Star F) :=
  RingHom.pi fun i => (std F).comp (Pi.evalRingHom (seq F) i)

def both (z : Chain (SquareGL (Star F) n)) (b : Chain (SquareGL (ℕ → F) n)) :=
  push (SquareGL.map (constant (Star F)) n) z - push (SquareGL.map (inside F) n) b

theorem limit_both (z : Chain (SquareGL (Star F) n)) (b : Chain (SquareGL (ℕ → F) n))
    (h : push (QuotientMap (seq F) n) b = z) :
    push (QuotientMap (seq (Star F)) n) (both z b) = diff z := by
  rw [both,map_sub,push_push,push_push,diff,← h,push_push,push_push,push_push]
  rfl

theorem eval_both (i : ℕ) (z : Chain (SquareGL (Star F) n))
    (b : Chain (SquareGL (ℕ → F) n)) :
    push (Ev (seq (Star F)) n i) (both z b) =
    z - push (SquareGL.map (std F) n) (push (Ev (seq F) n i) b) := by
  have e : (Ev (seq (Star F)) n i).comp (SquareGL.map (constant (Star F)) n) =
      MonoidHom.id _ := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    ext a b
    rfl
  rw [both,map_sub,push_push,push_push,push_push,e,push_id]
  rfl

theorem from_base (z : Chain (SquareGL F n)) :
    diff (push (SquareGL.map (std F) n) z) = 0 := by
  rw [diff,push_push,push_push]
  exact sub_self _

#print axioms limit_both
#print axioms eval_both
#print axioms from_base

end WeightProof.Twin

import TwinUniversal
import TwinSwap

/-!
It suffices to fill images of anti-invariant cycles in one fixed field per characteristic and solve the ground problem over the algebraic numbers.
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

def switch (F : Type) [Field F] (r : ℕ) :=
  change (swap F).toRingHom r

def skew (x : Chain (special (Star F) r)) :=
  let y := push (change (leg F) r) x
  y - push (switch F r) y

theorem flip_twice (F : Type) [Field F] (r : ℕ) :
    (switch F r).comp (switch F r) = .id _ := by
  apply MonoidHom.ext
  intro g
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact twice _

theorem skew_cycle {x : Chain (special (Star F) r)} (hx : x ∈ Cycle _ d) :
    skew x ∈ Cycle _ d :=
  (Cycle _ d).sub_mem (push_cycle _ hx) (push_cycle _ (push_cycle _ hx))

theorem skew_sign (x : Chain (special (Star F) r)) :
    push (switch F r) (skew x) = -skew x := by
  unfold skew
  dsimp only
  rw [map_sub,push_push (switch F r) (switch F r),flip_twice,push_id,neg_sub]

theorem skew_out (x : Chain (special (Star F) r)) :
    push (SquareGL.map (view F) n) (T.out _ (skew x)) = diff (T.out _ x) := by
  have e : (SquareGL.map (view F) n).comp (SquareGL.map (leg F) n) =
      SquareGL.map (left F) n := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    ext i j
    exact first_leg _
  have f : ((SquareGL.map (view F) n).comp (SquareGL.map (swap F).toRingHom n)).comp
      (SquareGL.map (leg F) n) = SquareGL.map (right F) n := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    ext i j
    exact other_leg _
  unfold skew
  dsimp only
  rw [map_sub,switch,← T.commute,← T.commute,← T.commute,map_sub,push_push,push_push,push_push,e,f]
  rfl

def Odd (T : Test r n) (F : Type) [Field F] (d : ℕ) : Prop :=
  ∀ x ∈ Cycle (special (Joint F) r) d, push (switch F r) x = -x →
    T.out _ x ∈ Boundary _ d

theorem exchange (h : Odd T F d) : Exchange T F d := by
  intro x hx
  rw [← skew_out]
  exact push_boundary _ (h _ (skew_cycle hx) (skew_sign _))

#print axioms flip_twice
#print axioms skew_cycle
#print axioms skew_sign
#print axioms skew_out
#print axioms exchange

end WeightProof.Twin

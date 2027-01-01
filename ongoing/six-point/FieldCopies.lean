import FieldSquare

/-!
Repetition followed by the additive interpolation, now on all chains over a commutative ring.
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

def stack (R : Type) [CommRing R] (n : ℕ) :
    (j : ℕ) → SquareGL R n →* SquareGL R (n*j)
  | 0 => 1
  | j+1 => join (stack R n j) (MonoidHom.id _)

theorem stack_field (F : Type) [Field F] (n j : ℕ) : stack F n j = repeatGL F n j := by
  unfold repeatGL
  induction j with
  | zero => rfl
  | succ j ih => rw [stack,copies,ih]

theorem stack_map (a : R →+* S) (n j : ℕ) (g : SquareGL R n) :
    SquareGL.map a _ (stack R n j g) = stack S n j (SquareGL.map a _ g) := by
  induction j with
  | zero =>
    change SquareGL.map a (n*0) 1 = 1
    rw [map_one]
  | succ j ih =>
    change SquareGL.map a (n*j+n) (SquareGL.block R _ _ (stack R n j g,g)) =
      SquareGL.block S _ _ (stack S n j (SquareGL.map a n g),SquareGL.map a n g)
    rw [SquareGL.map_block]
    exact congrArg (fun u => SquareGL.block S _ _ (u,SquareGL.map a n g)) ih

theorem stacked (a : R →+* S) (n j : ℕ) (x : Chain (SquareGL R n)) :
    push (SquareGL.map a _) (push (stack R n j) x) =
    push (stack S n j) (push (SquareGL.map a _) x) := by
  rw [push_push,push_push]
  exact congrArg (fun f => push f x) (MonoidHom.ext (stack_map a n j))

def startStep (R : Type) [CommRing R] (n d j : ℕ) :
    Chain (SquareGL R n) →ₗ[ℚ] Chain (SquareGL R (n*d)) :=
  if h : j < d then slope d (j+1) •
    ((push (SquareGL.pad R (Nat.mul_le_mul_left n h))).comp (push (stack R n (j+1)))) else 0

def start (R : Type) [CommRing R] (d n : ℕ) :=
  ∑ j ∈ Finset.range d, startStep R n d j

theorem start_commutes (a : R →+* S) (x : Chain (SquareGL R n)) :
    push (SquareGL.map a _) (start R d n x) = start S d n (push (SquareGL.map a _) x) := by
  rw [start,start,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [startStep,dite_eq_left (Finset.mem_range.mp hj),LinearMap.smul_apply,
    LinearMap.comp_apply,map_smul,padded,stacked]

theorem start_val (x : Bar F d n) :
    start F d n x.val = (additive F d n x).val := by
  change _ = (Cycle _ d).subtype (additive F d n x)
  rw [start,additive,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [startStep,copyStep,dite_eq_left (Finset.mem_range.mp hj),
    dite_eq_left (Finset.mem_range.mp hj),stack_field]
  rfl

#print axioms stack_field
#print axioms stack_map
#print axioms stacked
#print axioms start_commutes
#print axioms start_val

end WeightProof.FieldTest

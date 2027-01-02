import FieldProblem

/-!
The two-term rank-five test is natural under every change of commutative rings.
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

def squareOut (R : Type) [CommRing R] : Chain (special R 2) →ₗ[ℚ] Chain (SquareGL R 5) :=
  ((16:ℚ) • push (SquareGL.pad R (by decide : 2 ≤ 5)) -
    (push (SquareGL.pad R (by decide : 2*2 ≤ 5))).comp (push ((tensor 2).gl R))).comp
    (push (special R 2).subtype)

theorem padded (a : R →+* S) (h : r ≤ n) (x : Chain (SquareGL R r)) :
    push (SquareGL.map a n) (push (SquareGL.pad R h) x) =
    push (SquareGL.pad S h) (push (SquareGL.map a r) x) := by
  rw [push_push,push_push,Change.padding]

theorem represented (a : R →+* S) (u : PolyRep r n) (x : Chain (SquareGL R r)) :
    push (SquareGL.map a n) (push (u.gl R) x) =
    push (u.gl S) (push (SquareGL.map a r) x) := by
  rw [push_push,push_push,Change.representation]

theorem included (a : R →+* S) (x : Chain (special R n)) :
    push (SquareGL.map a n) (push (special R n).subtype x) =
    push (special S n).subtype (push (change a n) x) := by
  rw [push_push,push_push,change_inc]

theorem square_commutes (a : R →+* S) (x : Chain (special R 2)) :
    push (SquareGL.map a 5) (squareOut R x) = squareOut S (push (change a 2) x) := by
  simp only [squareOut,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    map_sub,map_smul,padded,represented,included]

def square : Test 2 5 := ⟨squareOut,square_commutes⟩

theorem square_val (x : Cycle (SGroup F 2) 4) :
    square.out F x.val = (TwoTerm.difference (SGroup F 2).subtype x).val := by
  change (16:ℚ) • push (SquareGL.pad F (by decide : 2 ≤ 5)) (push (SGroup F 2).subtype x.val) -
    push (SquareGL.pad F (by decide : 2*2 ≤ 5))
      (push ((tensor 2).gl F) (push (SGroup F 2).subtype x.val)) =
    (16:ℚ) • push ((SquareGL.pad F (by decide : 2 ≤ 5)).comp (SGroup F 2).subtype) x.val -
    push ((SquareGL.pad F (by decide : 2*2 ≤ 5)).comp
      (tens (SGroup F 2).subtype (SGroup F 2).subtype)) x.val
  rw [push_push,push_push,push_push,← tens_id]
  rfl

theorem square_solves (h : Vanishes F 2 4) : Solves square F 4 := by
  intro x hx
  let y : Cycle (SGroup F 2) 4 := ⟨x,hx⟩
  rw [square_val y]
  rcases finite_or_infinite F with hf|hf
  · have := hf
    let _ := Fintype.ofFinite (SquareGL F 5)
    exact finite_boundary (by decide) (TwoTerm.difference _ y).property
  rw [TwoTerm.difference_iff (special_subtype F 2)]
  by_contra ht
  exact ((seen_iff (by decide)).mpr ⟨2,seen_rep ht⟩) h

theorem square_iff (F : Type) [Field F] [IsAlgClosed F] :
    Vanishes F 2 4 ↔ Solves square F 4 := by
  refine ⟨square_solves,fun h => (TwoTerm.four_iff F).mpr ?_⟩
  intro x
  rw [← square_val]
  exact h _ x.property

#print axioms padded
#print axioms represented
#print axioms included
#print axioms square_commutes
#print axioms square_val
#print axioms square_solves
#print axioms square_iff

end WeightProof.FieldTest

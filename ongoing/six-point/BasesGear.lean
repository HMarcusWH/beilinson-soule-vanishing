import BasesMean

/-!
A common-rank criterion for equality of all the slots at once.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Bases

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


def gears (F : Type) [Field F] (n p : ℕ) : Subgroup (Equipment F n p) where
  carrier := {u | ∀ i, u i ∈ signs F n}
  one_mem' _ := (signs _ _).one_mem
  mul_mem' {_ _} hu hv i := (signs _ _).mul_mem (hu i) (hv i)
  inv_mem' {_} hu i := (signs _ _).inv_mem (hu i)

instance gearsFinite : Fintype (gears F n p) := by
  let code (t : gears F n p) (j : Fin p) : signs F n := ⟨t.val j,t.property j⟩
  exact Fintype.ofInjective code fun _ _ h => Subtype.ext (funext fun j =>
    congrArg Subtype.val (congrFun h j))

theorem gear_rel {x y : I → Equipment F n p}
    (h : ∀ j, Related (signs F n) (fun i => x i j) (fun i => y i j)) :
    Related (gears F n p) x y := by
  choose a ha using h
  refine ⟨a,fun i => ?_⟩
  choose t ht he using fun j => ha j i
  exact ⟨t,ht,funext he⟩

theorem gear_display {x y : Fin (d+1) → Equipment F n p}
    (h : Related (gears F n p) x y) :
    display d (bundle F n p) (List.ofFn x) = display d (bundle F n p) (List.ofFn y) := by
  rw [display_apply,display_apply,atFin_ofFn,atFin_ofFn]
  apply congrArg List.ofFn
  ext j
  exact row_related (related_map h (shaft F n j) (fun _ hu => hu j))

def raiseGear (F : Type) [Field F] (p : ℕ) (h : n ≤ m) :
    Equipment F n p →* Equipment F m p where
  toFun x j := SquareGL.pad F h (x j)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem display_raised (K : List (Equipment F n p)) (h : n ≤ m) :
    display d (bundle F m p) (K.map (raiseGear F p h)) = display d (bundle F n p) K := by
  rw [display_apply,display_apply,atFin_map]
  apply congrArg List.ofFn
  ext j
  exact row_pad (fun i => atFin d K i j) h

#print axioms gear_rel
#print axioms gear_display
#print axioms display_raised

end WeightProof.Bases

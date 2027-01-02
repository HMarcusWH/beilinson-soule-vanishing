import FrameBasis

/-!
Coordinate frames supply orbit representatives. A pointwise
stabilizer is identified by its fixed rows.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open Matrix Module WeightProof.Polar

variable {F : Type} [Field F] {m : ℕ}

def axis (F : Type) [Field F] (i : Fin n) : Vec F n := Pi.basisFun F (Fin n) i

def axes (F : Type) [Field F] (A : List (Fin n)) := A.map (axis F)

theorem axes_length (F : Type) [Field F] (A : List (Fin n)) :
    (axes F A).length = A.length := List.length_map _

theorem axes_base (F : Type) [Field F] {A : List (Fin n)} (h : A.Nodup) :
    Base (vectors F n) A.length (axes F A) := by
  apply row_base
  refine ⟨?_,axes_length _ _⟩
  have hh := (Pi.basisFun F (Fin n)).linearIndependent.comp A.get h.injective_get
  have hi := indep_ofFn hh
  change IndependentRows (List.ofFn (axis F ∘ A.get)) at hi
  rw [← List.map_ofFn,List.ofFn_get] at hi
  exact hi

theorem axis_row (g : Single F n) (i j : Fin n) :
    rowAct g (axis F i) j = g.val i j := by
  rw [rowAct,axis,Pi.basisFun_apply,single_vecMul,one_smul]
  rfl

theorem axis_entry (F : Type) [Field F] (i j : Fin n) :
    axis F i j = (1 : Mat F n) i j := by
  have hh := axis_row (1 : Single F n) i j
  rw [row_one] at hh
  exact hh

theorem map_fixed_iff {U W : Type} (f g : U → W) (A : List U) :
    A.map f = A.map g ↔ ∀ i ∈ A, f i = g i := by
  induction A with
  | nil => simp
  | cons i A ih => simp [ih]

theorem fixed_rows (g : Single F n) (A : List (Fin n)) :
    g ∈ fixers (vectors F n) (axes F A) ↔
      ∀ i ∈ A, ∀ j, g.val i j = (1 : Mat F n) i j := by
  change (A.map (axis F)).map (rowAct g) = A.map (axis F) ↔ _
  rw [List.map_map,map_fixed_iff]
  constructor
  · intro h i hi j
    rw [← axis_row,← axis_entry]
    exact congrFun (h i hi) j
  intro h i hi
  funext j
  rw [Function.comp_apply,axis_row,axis_entry,h i hi]

theorem axis_permute (F : Type) [Field F] (e : Equiv.Perm (Fin n)) :
    ∃ t : Single F n, ∀ i, rowAct t (axis F i) = axis F (e i) :=
  row_transport (Pi.basisFun F (Fin n)).linearIndependent
    ((Pi.basisFun F (Fin n)).linearIndependent.comp e e.injective)

#print axioms axes_length
#print axioms axes_base
#print axioms axis_row
#print axioms axis_entry
#print axioms map_fixed_iff
#print axioms fixed_rows
#print axioms axis_permute

end WeightProof.Frame

import FrameSurjection
import PolarBlock

/-!
Use independent lists of row vectors and right multiplication.
The condition is hereditary and stable under interchanging marks.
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

abbrev Vec (F : Type) (n : ℕ) := Fin n → F

def points (L : List (Vec F n)) := {a | a ∈ L}

def IndependentRows (L : List (Vec F n)) : Prop :=
  L.Nodup ∧ LinearIndepOn F id (points L)

variable {L K : List (Vec F n)}

omit [Field F] in
theorem points_eq (L : List (Vec F n)) : points L = Set.range L.get :=
  Set.ext fun _ => List.mem_iff_get

theorem indep_iff (L : List (Vec F n)) :
    IndependentRows L ↔ LinearIndependent F L.get := by
  rw [IndependentRows,List.nodup_iff_injective_get,points_eq]
  exact ⟨fun h => (linearIndepOn_range_iff h.1 id).mp h.2,fun h =>
    ⟨h.injective,(linearIndepOn_range_iff h.injective id).mpr h⟩⟩

theorem indep_ofFn {f : Fin m → Vec F n} (h : LinearIndependent F f) :
    IndependentRows (List.ofFn f) := by
  rw [indep_iff,show (List.ofFn f).get = f ∘ Fin.cast List.length_ofFn from
    funext (List.get_ofFn f)]
  exact h.comp _ (Fin.cast_injective _)

theorem indep_sub (hk : K.Sublist L) (hl : IndependentRows L) : IndependentRows K :=
  ⟨hl.1.sublist hk,hl.2.mono hk.subset⟩

theorem indep_flip (hl : IndependentRows L) : IndependentRows (flip L) := by
  have he : (flip L).Perm L := by
    match L with
    | [] | [_] => exact List.Perm.refl _
    | a::b::t => exact List.Perm.swap _ _ _
  exact ⟨he.nodup_iff.mpr hl.1,hl.2.mono (fun _ ha => he.mem_iff.mp ha)⟩

def rowAct (g : Single F n) (a : Vec F n) := a ᵥ* g.val

theorem row_one (a : Vec F n) : rowAct 1 a = a := vecMul_one a

theorem row_mul (g h : Single F n) (a : Vec F n) :
    rowAct (g*h) a = rowAct h (rowAct g a) := (vecMul_vecMul ..).symm

theorem row_inj (g : Single F n) : Function.Injective (rowAct g) :=
  Function.LeftInverse.injective (g := rowAct g⁻¹) fun a =>
    by rw [← row_mul,mul_inv_cancel,row_one]

theorem indep_move (L : List (Vec F n)) (hl : IndependentRows L) (g : Single F n) :
    IndependentRows (L.map (rowAct g)) := by
  have hr := ((indep_iff _).mp hl).map' g.val.vecMulLinear
    (LinearMap.ker_eq_bot.mpr (row_inj g))
  have hi := indep_ofFn hr
  change IndependentRows (List.ofFn (rowAct g ∘ L.get)) at hi
  rwa [← List.map_ofFn,List.ofFn_get] at hi

def vectors (F : Type) [Field F] (n : ℕ) : Design (Single F n) (Vec F n) where
  act := rowAct
  unit := row_one
  mult := row_mul
  good := IndependentRows
  empty := by
    rw [indep_iff]
    have : IsEmpty (Fin (List.nil (α := Vec F n)).length) := by simp
    exact linearIndependent_empty_type
  transport := indep_move
  sub := indep_sub
  turn := indep_flip

#print axioms points_eq
#print axioms indep_iff
#print axioms indep_ofFn
#print axioms indep_sub
#print axioms indep_flip
#print axioms row_one
#print axioms row_mul
#print axioms row_inj
#print axioms indep_move

end WeightProof.Frame

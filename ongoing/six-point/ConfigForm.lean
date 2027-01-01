import ConfigWords

/-!
Additive functions on one slot are exactly the functionals on the rational group completion.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.ConfigK

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


def single (l : Words M →ₗ[ℚ] ℚ) : Maps M
  | [x] => l (letter x)
  | _ => 0

theorem single_row (l : Words M →ₗ[ℚ] ℚ) : single l ∈ Ribbon.Row M 1 := by
  constructor
  · intro L hl
    match L with
    | [] | _::_::_ => rfl
    | [_] => exact (hl rfl).elim
  · intro L hl
    match L with
    | [] | _::_::_ => rfl
    | [a] =>
      have he : a = 1 := by simpa [eq_comm] using hl
      rw [he,single,letter_unit,map_zero]

theorem single_cob (l : Words M →ₗ[ℚ] ℚ) : δ M (single l) = 0 := by
  ext L
  by_cases hl : L.length = 2
  · obtain _|⟨x,L⟩ := L
    · simp at hl
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj hl)
    change l (letter y) - (l (letter (x*y)) - l (letter x)) = 0
    rw [letter_mul,map_add,add_sub_cancel_left,sub_self]
  exact (delta_row (single_row l)).1 _ hl

def learn {u : Maps M} (h : δ M u = 0) : Words M →ₗ[ℚ] ℚ :=
  realize (fun a => u [a]) (single_additive h)

theorem learn_letter {u : Maps M} (h : δ M u = 0) (a : M) :
    learn h (letter a) = u [a] := realize_letter _ _ _

theorem single_learn {u : Maps M} (h : δ M u = 0) (hs : u ∈ Ribbon.Row _ 1) :
    single (learn h) = u := by
  ext L
  by_cases hl : L.length = 1
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hl
    exact learn_letter h a
  rw [hs.1 _ hl,(single_row _).1 _ hl]

theorem single_inj : Function.Injective (single (M := M)) :=
  fun _ _ h => words_ext fun a => congrFun h [a]

theorem single_zero (M : Type) [CommMonoid M] : single (0 : Words M →ₗ[ℚ] ℚ) = 0 := by
  ext L
  match L with
  | [] | [_] | _::_::_ => rfl

theorem by_functionals {x y : V} (h : ∀ l : V →ₗ[ℚ] ℚ, l x = l y) : x = y := by
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  exact fun l => by rw [map_sub,h,sub_self]

#print axioms single_row
#print axioms single_cob
#print axioms learn_letter
#print axioms single_learn
#print axioms single_inj
#print axioms single_zero
#print axioms by_functionals

end WeightProof.ConfigK

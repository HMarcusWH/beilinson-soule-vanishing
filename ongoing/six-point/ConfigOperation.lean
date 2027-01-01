import ConfigSquare

/-!
The second Adams operation on the rational group completion in each simplicial degree.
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


open PolyRep

theorem signs_tensor (a : Single F n) (h : a ∈ signs F n) :
    (tensor n).gl F a ∈ signs F (n*n) :=
  ⟨mark_tensor h.1,by rw [← map_inv];exact mark_tensor h.2⟩

theorem signs_wedge (a : Single F n) (h : a ∈ signs F n) :
    (wedge n).gl F a ∈ signs F (wedgeRank n) :=
  ⟨mark_wedge h.1,by rw [← map_inv];exact mark_wedge h.2⟩

theorem square_related {a b : I → Single F n} (h : Related (signs F n) a b) :
    squareRow a = squareRow b := by
  rw [squareRow,squareRow,row_related (related_map h _ signs_tensor),
    row_related (related_map h _ signs_wedge)]

theorem square_pad (u : n ≤ m) (a : I → Single F n) :
    squareRow (SquareGL.pad F u ∘ a) = squareRow a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u
  have he : SquareGL.pad F u ∘ a = Bases.block a (fun _ => (1 : Single F k)) :=
    funext fun i => SquareGL.pad_add (a i) k
  rw [he,square_block]
  conv_lhs =>
    rhs
    rw [squareRow]
    simp only [Function.comp_def,map_one,row_trivial,letter_unit,smul_zero,sub_zero]
  rw [add_zero]

theorem square_agrees {x y : Pack F I} (h : Agrees x y) :
    squareRow x.cols = squareRow y.cols := by
  obtain ⟨m,hx,hy,e⟩ := h
  exact (square_pad hx x.cols).symm.trans ((square_related e).trans (square_pad hy y.cols))

def onBasis (F I : Type) [Field F] : Panel F I → Words (Panel F I) :=
  Quotient.lift (fun x : Pack F I => squareRow x.cols) (fun _ _ h => square_agrees h)

theorem onBasis_mul (x y : Panel F I) :
    onBasis F I (x*y) = onBasis F I x + onBasis F I y := by
  obtain ⟨n,a,rfl⟩ := row_exists x
  obtain ⟨m,b,rfl⟩ := row_exists y
  exact square_block a b

def adams (F I : Type) [Field F] : Module.End ℚ (Words (Panel F I)) :=
  realize (onBasis F I) onBasis_mul

theorem adams_letter (a : I → Single F n) :
    adams F I (letter (row a)) = squareRow a := realize_letter _ _ _

theorem adams_select (u : I' → I) (x : Words (Panel F I)) :
    adams F I' (transport (select F u) x) = transport (select F u) (adams F I x) := by
  suffices hh : (adams F I').comp (transport (select F u)) =
      (transport (select F u)).comp (adams F I) from DFunLike.congr_fun hh x
  apply words_ext
  intro v
  obtain ⟨n,a,rfl⟩ := row_exists v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,transport_letter,select_row,adams_letter,
    adams_letter,squareRow,squareRow,map_sub,map_smul,transport_letter,transport_letter]
  rfl

#print axioms signs_tensor
#print axioms signs_wedge
#print axioms square_related
#print axioms square_pad
#print axioms square_agrees
#print axioms onBasis_mul
#print axioms adams_letter
#print axioms adams_select

end WeightProof.ConfigK

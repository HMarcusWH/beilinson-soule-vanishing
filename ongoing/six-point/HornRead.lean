import HornCover

/-!
Identification of the signed-basis class of any lifted cover with its stable primitive.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Horn

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


open WeightProof.ConfigK

theorem encode_normal (a : Port F G) (x : Chain G) :
    encode d a (Slat.N x) = encode d a x := by
  apply by_functionals
  intro l
  rw [encode_move,encode_move,global_N (lin_global (value_move _ _))]

theorem encode_lift (f : G →* Single F n) (x : Fin (d+1) → G) :
    encode d ⟨n,f⟩ (liftSheet x) = letter (row (f ∘ x)) := by
  obtain ⟨s,hs⟩ := as_atom (x 0) (List.ofFn fun i : Fin d => x i.succ)
  rw [← List.ofFn_succ] at hs
  have he := points_size s
  rw [hs,List.length_ofFn] at he
  rw [liftSheet,← hs,atom_points,encode_one,cellOf,ite_eq_left (Nat.succ.inj he.symm),
    expose,hs,atFin_ofFn]

theorem encode_relation (a : Port F G) {x y : Chain G} (h : x-y ∈ Boundary G d) :
    (output F d).mkQ (encode d a x) = (output F d).mkQ (encode d a y) := by
  rw [← sub_eq_zero,← map_sub,← map_sub,zero_class]
  obtain ⟨z,_,e⟩ := h
  exact ⟨_,(encode_bd _ _ z).symm.trans (congrArg (encode d a) e)⟩

variable [Fintype I] {U : Subgroup G}

def reading (f : G →* Single F n) (x : I → Fin (d+1) → G) : Chains F d :=
  ∑ s, letter (row (f ∘ x s))

theorem cover_class (f : G →* Single F n) {x y : I → Fin (d+2) → G} (h : Cover U x y) :
    ∃ z : Slat.Cycle U (d+1), z.val.support.card ≤ 2 * Fintype.card I ∧
      (output F (d+1)).mkQ (reading f x - reading f y) =
        (comparison F d (symbol (f.comp U.subtype) (cl _ z))).val := by
  obtain ⟨z,hz,he,hb⟩ := cover_origin h
  refine ⟨⟨z,hz⟩,hb,?_⟩
  have eq := encode_relation (⟨n,f⟩ : Port F G) he
  rw [encode_normal,encode_push,map_sub] at eq
  simp only [sheets,map_sum,encode_lift] at eq
  rw [comparison_symbol]
  exact eq

#print axioms encode_normal
#print axioms encode_lift
#print axioms encode_relation
#print axioms cover_class

end WeightProof.Horn

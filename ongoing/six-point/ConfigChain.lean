import ConfigBoundary

/-!
Sending a homogeneous group chain to its basis configurations is a chain map.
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


def cellOf (d : ℕ) (a : Port F G) (s : Slat G) : Chains F d :=
  if s.len = d then letter (expose d (LinearBar.points s) a) else 0

def encode (d : ℕ) (a : Port F G) : Chain G →ₗ[ℚ] Chains F d :=
  Finsupp.linearCombination ℚ (cellOf d a)

theorem encode_one (s : Slat G) (a : Port F G) : encode d a (Slat.one s) = cellOf d a s := by
  rw [encode,Slat.one,Finsupp.linearCombination_single,one_smul]

theorem encode_move (a : Port F G) (l : Chains F d →ₗ[ℚ] ℚ) (x : Chain G) :
    l (encode d a x) = lin (value [a] (single l)) x := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [encode_one,lin_one,cellOf,Bases.value,points_size]
  by_cases h : s.len = d
  · rw [ite_eq_left h,ite_eq_left (by omega)];rfl
  · rw [ite_eq_right h,ite_eq_right (by omega),map_zero]

theorem encode_bd (d : ℕ) (a : Port F G) (x : Chain G) :
    encode d a (bd x) = down F d (encode (d+1) a x) := by
  apply by_functionals
  intro l
  have he := encode_move a (l.comp (down F d)) x
  rw [dual_down,value_step,lin_faces _ (value_empty _ _)] at he
  rw [encode_move,bd_eq,global_N (lin_global (value_move _ _))]
  exact he.symm

def encodeHom (d : ℕ) (a : Port F G) : Hom G d →ₗ[ℚ] Residue F d :=
  (Reln G d).liftQ (((output F d).mkQ.comp (encode d a)).comp (Slat.Cycle G d).subtype)
    (by
      intro y hy
      obtain ⟨x,_,he⟩ := show y.val ∈ Boundary G d from hy
      change (output F d).mkQ (encode d a y.val) = 0
      rw [← he,encode_bd,zero_class]
      exact ⟨_,rfl⟩)

theorem encodeHom_cl (a : Port F G) (x : Slat.Cycle G d) :
    encodeHom d a (cl d x) = (output F d).mkQ (encode d a x.val) := rfl

theorem encode_closed (a : Port F G) (x : Hom G (d+1)) :
    encodeHom (d+1) a x ∈ homology F d := by
  obtain ⟨z,rfl⟩ := cl_surj _ x
  change down F d (encode (d+1) a z.val) = 0
  rw [← encode_bd,(show bd z.val = 0 from z.property.2),map_zero]

#print axioms encode_one
#print axioms encode_move
#print axioms encode_bd
#print axioms encodeHom_cl
#print axioms encode_closed

end WeightProof.ConfigK

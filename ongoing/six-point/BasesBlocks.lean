import BasesSigned

/-!
Signed changes of basis are preserved by direct sum and padding.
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


theorem mark_block {a : Single F n} {b : Single F m} (ha : Mark a) (hb : Mark b) :
    Mark (SquareGL.block F n m (a,b)) := by
  intro i
  rw [SquareGL.block_val]
  cases i using Fin.addCases with
  | left i =>
    obtain ⟨j,c,hc,h⟩ := ha i
    refine ⟨j.castAdd m,c,hc,fun t => ?_⟩
    cases t using Fin.addCases <;> simp [Mat.block_LL,Mat.block_LR,h]
    intro ht
    have he := congrArg Fin.val ht
    simp at he
    omega
  | right i =>
    obtain ⟨j,c,hc,h⟩ := hb i
    refine ⟨j.natAdd n,c,hc,fun t => ?_⟩
    cases t using Fin.addCases <;> simp [Mat.block_RR,Mat.block_RL,h]
    intro ht
    have he := congrArg Fin.val ht
    simp at he
    omega

theorem signs_block {a : Single F n} {b : Single F m} (ha : a ∈ signs F n)
    (hb : b ∈ signs F m) : SquareGL.block F n m (a,b) ∈ signs F (n+m) := by
  refine ⟨mark_block ha.1 hb.1,?_⟩
  rw [← map_inv]
  exact mark_block ha.2 hb.2

theorem signs_pad {a : Single F n} (u : n ≤ m) (ha : a ∈ signs F n) :
    SquareGL.pad F u a ∈ signs F m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [SquareGL.pad_add]
  exact signs_block ha (Subgroup.one_mem _)


theorem sign_conj {f g : G →* Single F n} (ht : Permuted f g) :
    ∃ b ∈ signs F n, ∀ a, b * f a = g a * b := by
  obtain ⟨e,h⟩ := ht
  let P := (1 : Mat F n).submatrix e.symm id
  let Q := (1 : Mat F n).submatrix id e.symm
  have hpq : P * Q = 1 := by
    ext i j
    simp [P,Q,mul_apply,one_apply]
  have hqp : Q * P = 1 := by
    simp [Q,P,submatrix_mul_equiv]
  let b : SquareGL F n := ⟨P,Q,hpq,hqp⟩
  have hb (a) : b * f a = g a * b := by
    apply Units.ext
    change P * (f a).val = (g a).val * P
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    simp [P,mul_apply,one_apply,h,Equiv.symm_apply_eq]
  refine ⟨b,⟨?_,?_⟩,hb⟩
  · intro i
    exact ⟨e.symm i,1,Or.inl rfl,fun _ => one_apply⟩
  intro i
  refine ⟨e i,1,Or.inl rfl,fun t => ?_⟩
  change (1 : Mat F n) i (e.symm t) = _
  simp [one_apply,Equiv.eq_symm_apply]

#print axioms mark_block
#print axioms signs_block
#print axioms signs_pad
#print axioms sign_conj

end WeightProof.Bases

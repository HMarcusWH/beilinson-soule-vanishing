import CoefficientOps

/-!
A finite list of off-diagonal entries suffices after multiplying on both sides by the diagonal blocks.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Coefficients

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]


open WeightProof.Grid Stable WeightProof.Integral

variable {q l : ℕ}


open PolyRep WeightProof.Constants
open scoped Pointwise

variable [Algebra k F] {f : G →* Single F n} {g : G →* Single F m}


section
variable {f : G →* Single F (n+m)}

def corner (f : G →* Single F (n+m)) (a : G) : Matrix (Fin n) (Fin m) F :=
  (f a).val.submatrix (Fin.castAdd m) (Fin.natAdd n)

theorem corner_mul (h : Preserves f) (s t : G) :
    corner f (s*t) = leftBlock h s * corner f t + corner f s * rightBlock h t := by
  ext i j
  simp only [corner,map_mul,Units.val_mul,submatrix_apply,Matrix.mul_apply,Fin.sum_univ_add,
    Matrix.add_apply]
  rfl

theorem corner_one (f : G →* Single F (n+m)) : corner f 1 = 0 := by
  ext i j
  simp [corner,one_apply,-Fin.natAdd_eq_addNat]
  intro he
  have := congrArg Fin.val he
  simp only [Fin.val_castAdd,Fin.val_natAdd] at this
  omega

theorem corner_move (h : Preserves f) {K : Submodule k F} {s t : G}
    (hs : ∀ a b i j, (leftBlock h a * corner f s * rightBlock h b) i j ∈ K)
    (ht : ∀ a i j, (leftBlock h a * corner f t) i j ∈ K) :
    ∀ a i j, (leftBlock h a * corner f (s*t)) i j ∈ K := by
  intro a i j
  rw [corner_mul h,Matrix.mul_add,← Matrix.mul_assoc,← map_mul,
      ← Matrix.mul_assoc,Matrix.add_apply]
  exact K.add_mem (ht _ _ _) (hs _ _ _ _)

theorem corners (h : Preserves f) (hG : Group.FG G)
    (hl : Limited k (leftBlock h).toHomUnits)
    (hr : Limited k (rightBlock h).toHomUnits) :
    ∃ K : Submodule k F, K.FG ∧ ∀ t i j, corner f t i j ∈ K := by
  obtain ⟨A,hA,hL⟩ := hl
  obtain ⟨B,hB,hR⟩ := hr
  obtain ⟨S,hs,hS⟩ := Group.fg_iff.mp hG
  let T := S ∪ (fun s => s⁻¹) '' S
  have ht : T.Finite := hS.union (hS.image _)
  let : Finite T := ht
  obtain ⟨C,hC,hc⟩ := entries k (fun t : T => corner f t.val)
  let K := A * C * B
  have he (s : G) (hS : s ∈ T) (a b : G) :
      ∀ i j, (leftBlock h a * corner f s * rightBlock h b) i j ∈ K :=
    product (product (hL a) (hc ⟨s,hS⟩)) (hR b)
  refine ⟨K,(hA.mul hC).mul hB,fun t => ?_⟩
  suffices hh : ∀ a i j, (leftBlock h a * corner f t) i j ∈ K by
    simpa only [map_one,Matrix.one_mul] using hh 1
  have ht : t ∈ Subgroup.closure S := by rw [hs]; exact Subgroup.mem_top t
  induction ht using Subgroup.closure_induction_left with
  | one => intro a i j; rw [corner_one,Matrix.mul_zero,Matrix.zero_apply]; exact K.zero_mem
  | mul_left s hS t _ ih => exact corner_move h (he s (.inl hS)) ih
  | inv_mul_cancel s hS t _ ih => exact corner_move h (he _ (.inr ⟨s,hS,rfl⟩)) ih

end

#print axioms corner_mul
#print axioms corner_one
#print axioms corner_move
#print axioms corners

end WeightProof.Coefficients

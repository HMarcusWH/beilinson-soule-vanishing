import CoefficientSpace

/-!
Finite coefficient spaces under conjugation, sums, tensors and exterior squares.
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


theorem entries (k : Type) [Field k] [Algebra k F] {ι : Type} [Finite ι]
    (a : ι → Matrix (Fin n) (Fin m) F) :
    ∃ B : Submodule k F, B.FG ∧ ∀ z i j, a z i j ∈ B := by
  let e (x : ι × Fin n × Fin m) := a x.1 x.2.1 x.2.2
  exact ⟨_,Submodule.fg_span (Set.finite_range e),fun z i j =>
    Submodule.subset_span ⟨(z,i,j),rfl⟩⟩

theorem product {a : Matrix (Fin n) (Fin m) F} {b : Matrix (Fin m) (Fin d) F}
    {A B : Submodule k F} (ha : ∀ i j, a i j ∈ A) (hb : ∀ i j, b i j ∈ B)
    (i j) : (a*b) i j ∈ A*B := by
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ (fun u _ => Submodule.mul_mem_mul (ha i u) (hb u j))

theorem conjugate {g : G →* Single F n} (b : Single F n)
    (he : ∀ t, b * f t = g t * b) (h : Limited k g) : Limited k f := by
  obtain ⟨A,hA,hg⟩ := h
  obtain ⟨B,hB,hb⟩ := entries k (fun _ : Unit => b.val)
  obtain ⟨C,hC,hc⟩ := entries k (fun _ : Unit => (b⁻¹).val)
  refine ⟨C * (A * B),hC.mul (hA.mul hB),fun t => ?_⟩
  rw [show f t = b⁻¹ * (g t * b) by rw [← he,inv_mul_cancel_left],Units.val_mul,Units.val_mul]
  exact product (hc ()) (product (hg t) (hb ()))

theorem sum (hf : Limited k f) (hg : Limited k g) : Limited k (join f g) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  refine ⟨A ⊔ B,hA.sup hB,fun t i j => ?_⟩
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · rw [join_LL]; exact (show A ≤ A ⊔ B from le_sup_left) (ha _ _ _)
  · rw [join_LR]; exact Submodule.zero_mem _
  · rw [join_RL]; exact Submodule.zero_mem _
  · rw [join_RR]; exact (show B ≤ A ⊔ B from le_sup_right) (hb _ _ _)

theorem part (h : Limited k (join f g)) : Limited k f := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨A,hA,fun t i j => join_LL f g t i j ▸ ha t (i.castAdd m) (j.castAdd m)⟩

theorem tensor (hf : Limited k f) (hg : Limited k g) : Limited k (tens f g) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  refine ⟨A * B,hA.mul hB,fun t i j => ?_⟩
  obtain ⟨i,rfl⟩ := (@finProdFinEquiv n m).surjective i
  obtain ⟨j,rfl⟩ := (@finProdFinEquiv n m).surjective j
  rw [tens_entry]
  exact Submodule.mul_mem_mul (ha _ _ _) (hb _ _ _)

theorem square (h : Limited k f) : Limited k (exterior f) := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A * A,hA.mul hA,fun t i j => ?_⟩
  obtain ⟨i,rfl⟩ := (wedgeEquiv n).surjective i
  obtain ⟨j,rfl⟩ := (wedgeEquiv n).surjective j
  rw [exterior_entry]
  apply Submodule.sub_mem <;> exact Submodule.mul_mem_mul (ha _ _ _) (ha _ _ _)

#print axioms entries
#print axioms product
#print axioms conjugate
#print axioms sum
#print axioms part
#print axioms tensor
#print axioms square

end WeightProof.Coefficients

import TracePeel

/-!
Trace and eigenvalue control through subquotients in arbitrary characteristic.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.TraceWords

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]


open WeightProof.Grid Stable WeightProof.Integral

variable {q l : ℕ}


open PolyRep WeightProof.Constants WeightProof.Coefficients
open scoped Pointwise

variable [Algebra k F] {f : G →* Single F n} {g : G →* Single F m}

variable {S : Set G} {a b : ℕ}

open Polynomial

def ConstantRoots (k : Type) [Field k] [Algebra k F] (f : G →* Single F n)
    (S : Set G) (a : ℕ) : Prop :=
  ∀ s ∈ ball S a, ∀ x ∈ (f s).val.charpoly.roots, Over k x

theorem trace_sum [IsAlgClosed F] (hn : 0 < n) (M : Mat F n) :
    M.trace = M.charpoly.roots.sum := by
  let : NeZero n := ⟨hn.ne'⟩
  have he := (IsAlgClosed.splits M.charpoly).nextCoeff_eq_neg_sum_roots_of_monic M.charpoly_monic
  simp only [Polynomial.nextCoeff,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,
    ite_eq_right hn.ne'] at he
  rw [Matrix.trace_eq_neg_charpoly_coeff,Fintype.card_fin,he,neg_neg]

theorem traces [IsAlgClosed F] (hn : 0 < n) (h : ConstantRoots k f S a) :
    ConstantTraces k f S a := by
  intro t ht
  rw [trace_sum hn]
  refine Multiset.sum_induction (Over k) _ ?_ ⟨0,map_zero _⟩ (h t ht)
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  exact ⟨a+b,map_add _ _ _⟩

theorem conjugate_poly {g : G →* Single F n} (b : Single F n)
    (he : ∀ t, b * f t = g t * b) (t : G) :
    (f t).val.charpoly = (g t).val.charpoly := by
  rw [show f t = b⁻¹ * (g t * b) by rw [← he,inv_mul_cancel_left],
    Units.val_mul,Matrix.charpoly_mul_comm,← Units.val_mul,mul_inv_cancel_right]

theorem blocks_poly {f : G →* Single F (n+m)} (h : Preserves f) (t : G) :
    (f t).val.charpoly = (leftBlock h t).charpoly * (rightBlock h t).charpoly := by
  let e : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  have hh : reindex e.symm e.symm (f t).val =
      Matrix.fromBlocks (leftBlock h t) (corner f t) 0 (rightBlock h t) := by
    ext i j
    cases i <;> cases j <;> simp only [reindex_apply,Equiv.symm_symm,submatrix_apply,e,
      finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,fromBlocks_apply₁₁,
      fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply]
    · rfl
    · rfl
    · exact h t _ _
    · rfl
  rw [← Matrix.charpoly_reindex e.symm (f t).val,hh,Matrix.charpoly_fromBlocks_zero₂₁]

#print axioms trace_sum
#print axioms traces
#print axioms conjugate_poly
#print axioms blocks_poly

end WeightProof.TraceWords

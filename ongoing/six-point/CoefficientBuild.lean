import CoefficientCorner

/-!
Representations built from small ranks have finite coefficient spaces, with no restriction on the output rank.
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


theorem extension {f : G →* Single F (n+m)} (h : Preserves f) (hG : Group.FG G)
    (hl : Limited k (leftBlock h).toHomUnits)
    (hr : Limited k (rightBlock h).toHomUnits) : Limited k f := by
  obtain ⟨C,hC,hc⟩ := corners h hG hl hr
  obtain ⟨A,hA,hL⟩ := hl
  obtain ⟨B,hB,hR⟩ := hr
  refine ⟨A ⊔ B ⊔ C,(hA.sup hB).sup hC,fun t i j => ?_⟩
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · exact (show A ≤ A ⊔ B ⊔ C from le_sup_left.trans le_sup_left) (hL t _ _)
  · exact (show C ≤ A ⊔ B ⊔ C from le_sup_right) (hc t _ _)
  · rw [h]; exact Submodule.zero_mem _
  · exact (show B ≤ A ⊔ B ⊔ C from le_sup_right.trans le_sup_left) (hR t _ _)

theorem generated (hf : Cofactor.Faces G d) (hd : 2 ≤ d) : Group.FG G := by
  obtain ⟨U,hu,hc⟩ := hf
  refine Group.fg_iff.mpr ⟨_,hc,Set.Finite.subset
    (Set.finite_iUnion (fun j => (show (U j : Set G).Finite from @Set.toFinite _ _ (hu j)))) ?_⟩
  rintro t ⟨i,hi⟩
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  by_cases he : a = i
  · exact Set.mem_iUnion.mpr ⟨b,hi b (by subst i; simp [a,b,Fin.ext_iff])⟩
  · exact Set.mem_iUnion.mpr ⟨a,hi a he⟩

theorem built (k : Type) [Field k] [Algebra k F] (hf : Cofactor.Faces G d)
    (hd : 2 ≤ d) (h : Built G F d f) : Limited k f := by
  induction h with
  | lower g ha => exact of_model (Cofactor.of_faces k hf ha g)
  | constant l =>
    obtain ⟨A,hA,h⟩ := entries k (fun _ : Unit => (1 : Mat F l))
    exact ⟨A,hA,fun _ => h ()⟩
  | equivalent b he _ ih => exact conjugate b he ih
  | extension he _ _ il ir => exact extension he (generated hf hd) il ir
  | add _ _ il ir => exact sum il ir
  | cancel _ _ il _ => exact part il
  | tensor _ _ il ir => exact tensor il ir
  | wedge _ ih => exact square ih

#print axioms extension
#print axioms generated
#print axioms built

end WeightProof.Coefficients

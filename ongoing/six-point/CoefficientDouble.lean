import HornWhole

/-!
The larger small-rank bound also holds under representation operations, without a lower-weight hypothesis.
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


theorem double_generated (h : Cofactor.DoubleFaces G d) (hd : 3 ≤ d) : Group.FG G := by
  obtain ⟨U,p,hu,_,h1,hc⟩ := h
  exact Group.fg_iff.mpr ⟨_,hc,Cofactor.finite_arrows hd hu h1⟩

theorem double_built (k : Type) [Field k] [Algebra k F] (hf : Cofactor.DoubleFaces G d)
    (hd : 3 ≤ d) (h : Built G F d f) : Limited k f := by
  have hgen := double_generated hf hd
  induction h with
  | lower g ha => exact of_model (Cofactor.double_model k hf hd ha g)
  | constant l =>
    obtain ⟨A,hA,h⟩ := Coefficients.entries k (fun _ : Unit => (1 : Mat F l))
    exact ⟨A,hA,fun _ => h ()⟩
  | equivalent b he _ ih => exact conjugate b he ih
  | extension he _ _ il ir => exact extension he hgen il ir
  | add _ _ il ir => exact Coefficients.sum il ir
  | cancel _ _ il _ => exact part il
  | tensor _ _ il ir => exact tensor il ir
  | wedge _ ih => exact square ih

#print axioms double_generated
#print axioms double_built

end WeightProof.Coefficients

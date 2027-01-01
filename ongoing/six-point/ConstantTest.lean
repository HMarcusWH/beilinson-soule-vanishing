import ConstantDecomposition

/-!
Descent of the whole homology symbol and its weight, and an exclusion including all construction rules.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Constants

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]


open WeightProof.Grid Stable WeightProof.Integral

variable {q l : ℕ}


variable (k : Type) [Field k] [Algebra k F] [IsAlgClosed k]

theorem constant_symbol (hf : Cofactor.Faces G d) (f : G →* Single F n) (hn : n < d) :
    ∃ r : G →* Single k n, ∀ (l : ℕ), 0 < l → ∀ x : Hom G l,
      symbol f x = Change.stable (algebraMap k F) l (symbol r x) := by
  obtain ⟨r,hr⟩ := descend_faces k hf f hn
  exact ⟨r,fun l hl x => (hr l hl x).trans (scalar_symbol _ hl r x)⟩

theorem constant_detect (hf : Cofactor.Faces G d) (f : G →* Single F n) (hn : n < d)
    (hl : 0 < l) (hv : Vanishes k q l) (x : Hom G l) :
    detect q f x = 0 := by
  obtain ⟨r,hr⟩ := descend_faces k hf f hn
  rw [detect_apply,hr l hl]
  exact scalar_zero _ hl hv r x

theorem constant_built (hf : Cofactor.Faces G d) (f : G →* Single F n) (hb : Built G F d f)
    (hl : 0 < l) (hv : Vanishes k q l) (hs : NoSplit F l q) (x : Hom G l) :
    detect q f x = 0 :=
  built_mem (S := ⊥) hl hs x (fun _ hn g => constant_detect k hf g hn hl hv x) hb

#print axioms constant_symbol
#print axioms constant_detect
#print axioms constant_built

end WeightProof.Constants

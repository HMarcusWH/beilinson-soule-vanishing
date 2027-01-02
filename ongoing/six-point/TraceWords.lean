import HornGrowth

/-!
Padded symmetric words and their matrix spans over a chosen subfield.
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

def letters (S : Set G) : Set G := insert 1 (S ∪ (fun s => s⁻¹) '' S)

def ball (S : Set G) (a : ℕ) := letters S ^ a

def words (f : G →* Single F n) (S : Set G) (a : ℕ) : Set (Mat F n) :=
  (fun t => (f t).val) '' ball S a

def space (k : Type) [Field k] [Algebra k F] (f : G →* Single F n)
    (S : Set G) (a : ℕ) : Submodule k (Mat F n) := Submodule.span k (words f S a)

theorem one_ball (S : Set G) (a : ℕ) : (1 : G) ∈ ball S a :=
  Set.one_mem_pow (Set.mem_insert _ _)

theorem ball_le (h : a ≤ b) : ball S a ⊆ ball S b :=
  Set.pow_subset_pow_right (Set.mem_insert _ _) h

theorem ball_add {s t : G} (hs : s ∈ ball S a) (ht : t ∈ ball S b) :
    s*t ∈ ball S (a+b) := by
  rw [ball,pow_add]
  exact Set.mem_mul.mpr ⟨_,hs,_,ht,rfl⟩

theorem finite_ball (hs : S.Finite) (a : ℕ) : (ball S a).Finite := by
  have he : (letters S).Finite := (hs.union (hs.image _)).insert _
  induction a with
  | zero => simp [ball]
  | succ a ih =>
    rw [ball,pow_succ]
    exact ih.mul he

theorem finite_space (k : Type) [Field k] [Algebra k F] (hs : S.Finite) (a : ℕ)
    (f : G →* Single F n) : (space k f S a).FG :=
  Submodule.fg_span ((finite_ball hs _).image _)

theorem member {t : G} (ht : t ∈ ball S a) : (f t).val ∈ space k f S a :=
  Submodule.subset_span (Set.mem_image_of_mem _ ht)

theorem monotone (h : a ≤ b) : space k f S a ≤ space k f S b :=
  Submodule.span_mono (Set.image_mono (ball_le h))

#print axioms one_ball
#print axioms ball_le
#print axioms ball_add
#print axioms finite_ball
#print axioms finite_space
#print axioms member
#print axioms monotone

end WeightProof.TraceWords

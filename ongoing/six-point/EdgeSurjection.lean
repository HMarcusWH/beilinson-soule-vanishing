import EdgeMixed
import FieldNewton

/-!
Nontop weight detection is surjective in determinant-one rank d-1, without lower-degree vanishing.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.BoundaryDegree

open PolyRep Stable WeightProof.Integral WeightProof.Grid WeightProof.Polar
variable {F : Type} [Field F]


variable {G H : Type} [Group G] [Group H] {d w n m p q : ℕ}

open WeightProof.OneCycle WeightProof.Frame WeightProof.Newton Matrix

open WeightProof.Fibre

theorem twist_difference [Infinite F] (hd : 3 ≤ d) (hw : w ≠ d)
    (χ : G →* Fˣ) (f : G →* Single F n) (x : Hom G d) :
    detect w (twist χ f) x - detect w f x ∈ inside F (d-1) d w := by
  rw [← detect_perm (twist_perm χ f),detect_perm (perm_tens_swap f (line χ))]
  exact line_difference hd hw _ _ _

theorem inside_rank [IsAlgClosed F] (hd : 3 ≤ d) (hw : w ≠ d)
    (f : G →* Single F (d-1)) (x : Hom G d) :
    detect w f x ∈ inside F (d-1) d w := by
  obtain ⟨y,hy⟩ := cover_surj (base_cover (inverseDet f) (by omega : 0 < d-1)) d x
  have he := twist_difference hd hw (rootMap (inverseDet f) (d-1))
    (f.comp (baseMap (inverseDet f) (d-1))) y
  rw [← detect_comp w f,hy] at he
  exact ((inside _ _ _ _).sub_mem_iff_right (inside_special (normalized_special f) y)).mp he

theorem special_surjective [IsAlgClosed F] (hd : 3 ≤ d) (hw : w ≠ d) :
    Function.Surjective (detect (d := d) w (SGroup F (d-1)).subtype) := by
  intro z
  obtain ⟨x,rfl⟩ := (show Function.Surjective (pick F d w) from Submodule.mkQ_surjective _) z
  obtain ⟨y,rfl⟩ := project_surj (by omega : 2 ≤ d) x
  exact inside_rank hd hw (MonoidHom.id _) y

open WeightProof.FieldTest

theorem special_iff [IsAlgClosed F] (hd : 3 ≤ d) (hw : w ≠ d) :
    Vanishes F w d ↔ Solves (newton (d-1) d w) F d := by
  have hp : 0 < d := by omega
  refine ⟨newton_solves hp (by omega),?_⟩
  intro h
  by_contra ht
  obtain ⟨n,y,hy⟩ := (seen_iff hp).mp ht
  obtain ⟨x,hx⟩ := special_surjective (F := F) hd hw (detect w (MonoidHom.id _) y)
  obtain ⟨z,rfl⟩ := cl_surj d x
  have hh := h _ z.property
  rw [newton_val w z,result_iff hp (by omega)] at hh
  exact hy (hx.symm.trans hh)

#print axioms twist_difference
#print axioms inside_rank
#print axioms special_surjective
#print axioms special_iff

end WeightProof.BoundaryDegree

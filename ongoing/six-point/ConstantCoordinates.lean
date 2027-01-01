import ConstantAxes

/-!
The lower left block is zero and every coefficient of the upper left block lies in the constant field.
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


variable [Algebra k F] {L : Submodule k (Vec F (m+n))}
    {e : Basis (Fin m) k L} {b : Single F (m+n)}
    {f g : G →* Single F (m+n)}


theorem left_entry (hb : OnAxes b e) (x : L) (i : Fin m) :
    (b.val *ᵥ x.val) (i.castAdd n) = algebraMap k F (e.repr x i) := by
  rw [on_axes hb,Finset.sum_apply]
  simp [Pi.single_apply]

theorem right_entry (hb : OnAxes b e) (x : L) (i : Fin n) :
    (b.val *ᵥ x.val) (i.natAdd m) = 0 := by
  rw [on_axes hb,Finset.sum_apply]
  have h (j : Fin m) : i.natAdd m ≠ j.castAdd n := by
    intro h
    have he : m+i.val = j.val := congrArg Fin.val h
    omega
  exact Finset.sum_eq_zero fun j _ => by simp [h]

def live (f : G →* Single F m) (t : G) : Module.End F (Vec F m) :=
  (f t).val.mulVecLin

theorem col_source (hb : OnAxes b e) (hL : Invariant (live f) L)
    (hc : ∀ t, b * f t = g t * b) (t : G) (j : Fin m) :
    ∃ x : L, (g t).val.col (j.castAdd n) = b.val *ᵥ x.val := by
  refine ⟨⟨_,hL t _ (e j).prop⟩,?_⟩
  change _ = b.val *ᵥ ((f t).val *ᵥ (e j).val)
  rw [mulVec_mulVec,← Units.val_mul,hc,Units.val_mul,← mulVec_mulVec,hb j,mulVec_single_one]

theorem block (hb : OnAxes b e) (hL : Invariant (live f) L)
    (hc : ∀ t, b * f t = g t * b) :
    ∃ h : Preserves g, ∀ t i j, leftBlock h t i j ∈ Set.range (algebraMap k F) := by
  have he := col_source hb hL hc
  have h : Preserves g := by
    intro t i j
    obtain ⟨x,hx⟩ := he t j
    exact (congrFun hx (i.natAdd m)).trans (right_entry hb x i)
  refine ⟨h,fun t i j => ?_⟩
  obtain ⟨x,hx⟩ := he t j
  exact ⟨_,((congrFun hx (i.castAdd n)).trans (left_entry hb x i)).symm⟩

#print axioms left_entry
#print axioms right_entry
#print axioms col_source
#print axioms block

end WeightProof.Constants

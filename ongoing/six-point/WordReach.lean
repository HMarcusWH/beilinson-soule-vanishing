import WordBoundary

/-!
Canonical subspaces for testing simultaneous changes. Start with the images
of the arrow differences, close under all remaining steps and returns, and
test that each remaining difference annihilates the resulting subspace.
-/

noncomputable section
set_option autoImplicit false

open scoped Classical
open Module

namespace WeightProof.Recognizable

variable {k I J V W : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

variable {A B : I → V ≃ₗ[k] V} {i j : I}

def defect (A B : I → V ≃ₗ[k] V) (j : I) (x : V) : V :=
  (A j).symm (B j x - A j x)

def reach (A B : I → V ≃ₗ[k] V) (i : I) : Submodule k V :=
  Submodule.span k {y | ∃ j, j ≠ i ∧ ∃ (x : V) (w : Path I),
    avoid i w ∧ travel A w (defect A B j x) = y}

theorem reach_start (A B : I → V ≃ₗ[k] V) (h : j ≠ i) (x : V) :
    defect A B j x ∈ reach A B i :=
  Submodule.subset_span ⟨j,h,x,[],by simp [avoid],rfl⟩

theorem reach_step (A B : I → V ≃ₗ[k] V) (i : I) {a b : I} (ha : a ≠ i) (hb : b ≠ i)
    {x : V} (hx : x ∈ reach A B i) : (A b).symm (A a x) ∈ reach A B i := by
  suffices hh : reach A B i ≤ (reach A B i).comap (step A (a,b)).toLinearMap from hh hx
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,y,w,hw,rfl⟩
  exact Submodule.subset_span ⟨j,hj,y,(a,b)::w,(avoid_cons ..).mpr ⟨⟨ha,hb⟩,hw⟩,rfl⟩

def targetReach (A B : I → V ≃ₗ[k] V) (i : I) : Submodule k V :=
  Submodule.span k {y | ∃ j, j ≠ i ∧ ∃ x ∈ reach A B i, A j x = y}

theorem reach_go (A B : I → V ≃ₗ[k] V) (hj : j ≠ i)
    {x : V} (hx : x ∈ reach A B i) : A j x ∈ targetReach A B i :=
  Submodule.subset_span ⟨j,hj,x,hx,rfl⟩

theorem reach_back (A B : I → V ≃ₗ[k] V) (hj : j ≠ i)
    {x : V} (hx : x ∈ targetReach A B i) : (A j).symm x ∈ reach A B i := by
  suffices hh : targetReach A B i ≤ (reach A B i).comap (A j).symm.toLinearMap from hh hx
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,y,hy,rfl⟩
  exact reach_step A B i ha hj hy

theorem reach_least {L M : I → Submodule k V} (h : Layers A B L M) (i : I) :
    reach A B i ≤ L i := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,x,w,hw,rfl⟩
  induction w with
  | nil => exact (h i j hj).2.1 _ ((h i j hj).2.2.2 x)
  | cons b w ih =>
    obtain ⟨⟨hb,hc⟩,hw'⟩ := (avoid_cons ..).mp hw
    exact (h i _ hc).2.1 _ ((h i _ hb).1 _ (ih hw'))

def Test (A B : I → V ≃ₗ[k] V) : Prop :=
  ∀ i j, j ≠ i → ∀ x ∈ reach A B i, B j x = A j x

theorem test_layers (h : Test A B) : Layers A B (reach A B) (targetReach A B) := by
  intro i j hj
  refine ⟨fun _ => reach_go A B hj,fun _ => reach_back A B hj,h i j hj,fun x => ?_⟩
  have hh := reach_go A B hj (reach_start A B hj x)
  rwa [defect,LinearEquiv.apply_symm_apply] at hh

theorem test_iff : Test A B ↔ ∃ L M, Layers A B L M := by
  refine ⟨fun h => ⟨_,_,test_layers h⟩,?_⟩
  rintro ⟨L,M,h⟩ i j hj x hx
  exact (h i j hj).2.2.1 x (reach_least h i hx)

#print axioms reach_start
#print axioms reach_step
#print axioms reach_go
#print axioms reach_back
#print axioms reach_least
#print axioms test_layers
#print axioms test_iff

end WeightProof.Recognizable

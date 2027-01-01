import TraceWords

/-!
A single stationary step contains the entire group and bounds every coefficient.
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

theorem left {t : G} (ht : t ∈ letters S)
    {A : Mat F n} (h : A ∈ space k f S a) : (f t).val * A ∈ space k f S (a+1) := by
  unfold space at h
  induction h using Submodule.span_induction with
  | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
  | add v w _ _ e g => rw [Matrix.mul_add]; exact Submodule.add_mem _ e g
  | smul a v _ e => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ a e
  | mem v hv =>
    obtain ⟨s,hs,rfl⟩ := hv
    have hh : t ∈ ball S 1 := by rw [ball,pow_one]; exact ht
    rw [← Units.val_mul,← map_mul,add_comm]
    exact member (ball_add hh hs)

def Level (k : Type) [Field k] [Algebra k F] (f : G →* Single F n)
    (S : Set G) (a : ℕ) : Prop := space k f S (a+1) ≤ space k f S a

theorem reached (hg : Subgroup.closure S = ⊤) (h : Level k f S a) (t : G) :
    (f t).val ∈ space k f S a := by
  have ht : t ∈ Subgroup.closure S := by rw [hg]; trivial
  induction ht using Subgroup.closure_induction_left with
  | one => exact member (one_ball S a)
  | mul_left s hs t _ ih =>
    rw [map_mul,Units.val_mul]
    exact h (left (Set.mem_insert_of_mem _ (.inl hs)) ih)
  | inv_mul_cancel s hs t _ ih =>
    rw [map_mul,Units.val_mul]
    exact h (left (t := s⁻¹) (Set.mem_insert_of_mem _ (.inr ⟨s,hs,rfl⟩)) ih)

theorem limited (hs : S.Finite) (hg : Subgroup.closure S = ⊤)
    (h : Level k f S a) : Limited k f := by
  let e (p : Fin n × Fin n) : Mat F n →ₗ[k] F :=
    { toFun := fun A => A p.1 p.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let L : Submodule k F := ⨆ p, (space k f S a).map (e p)
  refine ⟨L,Submodule.fg_iSup _ (fun _ => (finite_space k hs a f).map _),fun t i j => ?_⟩
  apply le_iSup (fun p : Fin n × Fin n => (space k f S a).map (e p)) (i,j)
  exact ⟨_,reached hg h t,rfl⟩

#print axioms left
#print axioms reached
#print axioms limited

end WeightProof.TraceWords

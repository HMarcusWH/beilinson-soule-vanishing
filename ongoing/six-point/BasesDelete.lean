import BasesPresent

/-!
Alternating deletion on configurations, pulled back to homogeneous group tuples.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Bases

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


theorem indexed_faces {X : Type} (f : List X → ℚ) (K : List X) {n : ℕ} (h : K.length = n) :
    faces f K = ∑ i : Fin n, (-1:ℚ)^i.val * f (K.eraseIdx i.val) := by
  induction K generalizing n f with
  | nil => subst n; simp [faces]
  | cons a K ih =>
    subst n
    rw [faces,List.length_cons,Fin.sum_univ_succ,ih _ rfl]
    simp [pow_succ,Finset.sum_neg_distrib,sub_eq_add_neg]

def up (F : Type) [Field F] (d : ℕ) :
    Maps (Disc F d) →ₗ[ℚ] Maps (Disc F (d+1)) :=
  ∑ i : Fin (d+2), (-1:ℚ)^i.val • draw (select F i.succAbove)

theorem up_apply (h : Maps (Disc F d)) (z : List (Disc F (d+1))) :
    up F d h z = ∑ i : Fin (d+2), (-1:ℚ)^i.val * h (z.map (select F i.succAbove)) := by
  simp only [up,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,draw,LinearMap.coe_mk,AddHom.coe_mk]

def value (L : List (Port F G)) (h : Maps (Disc F d)) (K : List G) :=
  if K.length = d+1 then h (display d L K) else 0

theorem value_step (L : List (Port F G)) (h : Maps (Disc F d)) :
    value L (up F d h) = faces (value L h) := by
  ext K
  by_cases hk : K.length = d+2
  · rw [value,ite_eq_left hk,up_apply,indexed_faces _ K hk]
    apply Finset.sum_congr rfl
    intro i _
    have hv : (K.eraseIdx i.val).length = d+1 := by
      rw [List.length_eraseIdx_of_lt (by rw [hk]; exact i.isLt),hk];rfl
    rw [value,ite_eq_left hv,display_cut]
  rw [value,ite_eq_right hk]
  exact (faces_zero fun _ _ he => ite_eq_right (by omega)).symm

theorem up_up (u : Maps (Disc F d)) : up F (d+1) (up F d u) = 0 := by
  ext L
  obtain ⟨n,p,K,hk,rfl⟩ := present_one L
  have he := congrFun (value_step (bundle F n p) (up F d u)) K
  rw [value_step _ u,faces_sq,value,ite_eq_left hk] at he
  exact he

#print axioms indexed_faces
#print axioms up_apply
#print axioms value_step
#print axioms up_up

end WeightProof.Bases

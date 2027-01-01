import GridBoundary
import GridSection

/-!
Comparison to cycles in both coordinates. Applying the two chosen
homotopies proves that this loses no product homology. We use only
the representative map and its kernel, avoiding a choice of bases
for the homology spaces.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

namespace WeightProof.Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H]

theorem parity_rise (x : Chain G) : parity (rise x) = -rise (parity x) := by
  rw [expand x]
  simp only [map_sum,map_smul,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [parity_apply (graded_le (rise_graded (one_mem _))),parity_apply (one_mem _),
    map_smul,pow_succ,mul_neg_one,neg_smul,smul_neg]

omit [Group G] in
theorem parity_parity (x : Chain G) : parity (parity x) = x := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  apply congrArg (x s • ·)
  rw [parity_apply (one_mem _),map_smul,parity_apply (one_mem _),smul_smul,← mul_pow,
    neg_mul_neg,one_mul,one_pow,one_smul]

theorem parity_project (x : Chain G) : parity (project x) = project (parity x) := by
  rw [project_eq,project_eq (parity x),map_sub,map_sub,parity_bd,parity_rise,map_neg,
    neg_neg,parity_rise,parity_bd,map_neg,neg_neg]

theorem project_degree {x : Chain G} (hx : x ∈ Degree G d) : project x ∈ Degree G d := by
  rw [project_eq]
  refine (Degree ..).sub_mem ((Degree ..).sub_mem hx (graded_le (bd_graded (rise_graded hx)))) ?_
  cases d with
  | zero =>
    rw [bd_eq,raw_zero hx,map_zero,map_zero]
    exact zero_mem _
  | succ d =>
    have h := bd_graded (N_graded hx)
    rw [bd_N] at h
    exact graded_le (rise_graded (graded_le h))

def splitMap : Box G H →ₗ[ℚ] Box G H := boxMap project project

def adjust : Box G H →ₗ[ℚ] Box G H :=
  boxMap rise LinearMap.id + boxMap (parity.comp project) rise

theorem adjust_rect (x : Chain G) (y : Chain H) :
    adjust (rect x y) = rect (rise x) y + rect (parity (project x)) (rise y) := by
  rw [adjust,LinearMap.add_apply,box_rect,box_rect,LinearMap.id_apply,LinearMap.comp_apply]

theorem adjust_total {z : Box G H} (hz : z ∈ Total G H d) :
    adjust z ∈ Total G H (d+1) := by
  refine by_total _ hz fun s t h => ?_
  rw [← rect_one,adjust_rect]
  apply (Total ..).add_mem
  · rw [show d+1 = s.len+1+t.len by omega]
    exact rect_total (graded_le (rise_graded (one_mem s))) (one_mem t)
  rw [show d+1 = s.len+(t.len+1) by omega]
  exact rect_total (parity_degree (project_degree (one_mem s))) (graded_le (rise_graded (one_mem t)))

private theorem split_rect (x : Chain G) (y : Chain H) :
    boundary (adjust (rect x y)) + adjust (boundary (rect x y)) =
    rect x y - splitMap (rect x y) := by
  have hb : bd (parity (project x)) = 0 := by
    have he := parity_bd (project x)
    rwa [bd_project,map_zero,eq_comm,neg_eq_zero] at he
  rw [adjust_rect,map_add,boundary_rect,boundary_rect,boundary_rect,map_add,
    adjust_rect,adjust_rect,parity_rise,parity_parity,hb,
    project_bd,map_zero,← parity_project,parity_parity,splitMap,box_rect]
  simp only [project_eq,map_sub,map_zero,map_neg,LinearMap.neg_apply,LinearMap.zero_apply,
    LinearMap.sub_apply]
  abel

theorem split_identity (z : Box G H) :
    boundary (adjust z) + adjust (boundary z) = z - splitMap z := by
  rw [split_box z]
  simp only [map_sum,map_smul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,
    ← smul_add,← smul_sub,← rect_one,split_rect]

theorem split_boundary (z : Box G H) : splitMap (boundary z) = 0 := by
  rw [split_box z]
  simp only [map_sum,map_smul,← rect_one,boundary_rect,splitMap,map_add,box_rect,project_bd,
    map_zero,LinearMap.zero_apply,zero_add,smul_zero,Finset.sum_const_zero]

theorem split_bounds {z : Box G H} (hz : z ∈ Bounds G H d) : splitMap z = 0 := by
  obtain ⟨w,_,rfl⟩ := hz
  exact split_boundary w

theorem split_difference {z : Box G H} (hz : z ∈ Total G H d) (he : boundary z = 0) :
    z - splitMap z ∈ Bounds G H d := by
  refine ⟨_,adjust_total hz,?_⟩
  have hh := split_identity z
  rwa [he,map_zero,add_zero] at hh

#print axioms parity_rise
#print axioms parity_parity
#print axioms parity_project
#print axioms project_degree
#print axioms adjust_rect
#print axioms adjust_total
#print axioms split_identity
#print axioms split_boundary
#print axioms split_bounds
#print axioms split_difference

end WeightProof.Grid

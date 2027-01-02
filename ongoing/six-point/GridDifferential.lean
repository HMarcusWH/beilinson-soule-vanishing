import GridSign

/-!
Product boundary, functoriality and right-coinvariant normalization.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

namespace WeightProof.Grid

variable {G H I J P Q : Type} {d p q : ℕ}

def differential : Box G H →ₗ[ℚ] Box G H :=
  boxMap raw LinearMap.id + boxMap parity raw

def along (f : G → I) (g : H → J) := boxMap (send f) (send g)

theorem differential_rect (x : Chain G) (y : Chain H) :
    differential (rect x y) = rect (raw x) y + rect (parity x) (raw y) := by
  rw [differential,LinearMap.add_apply,box_rect,box_rect,LinearMap.id_apply]

theorem differential_squared (z : Box G H) : differential (differential z) = 0 := by
  rw [split_box z,map_sum,map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_smul,map_smul,← rect_one,differential_rect,map_add,differential_rect,differential_rect,
    raw_raw,raw_raw,parity_raw]
  simp

theorem differential_total {z : Box G H} (hz : z ∈ Total G H d) :
    differential z ∈ Total G H (d-1) := by
  refine by_total _ hz fun s t h => ?_
  rw [← rect_one,differential_rect]
  apply (Total _ _ _).add_mem
  · by_cases h0 : s.len = 0
    · have h' : one s ∈ Degree G 0 := h0 ▸ one_mem s
      rw [raw_zero h',map_zero,LinearMap.zero_apply]
      exact zero_mem _
    rw [show d-1 = s.len-1+t.len by omega]
    exact rect_total (raw_degree (one_mem _)) (one_mem _)
  by_cases h0 : t.len = 0
  · have h' : one t ∈ Degree H 0 := h0 ▸ one_mem t
    rw [raw_zero h',map_zero]
    exact zero_mem _
  rw [show d-1 = s.len+(t.len-1) by omega]
  exact rect_total (parity_degree (one_mem _)) (raw_degree (one_mem _))

theorem differential_zero {z : Box G H} (hz : z ∈ Total G H 0) : differential z = 0 := by
  change differential z ∈ (⊥ : Submodule ℚ (Box G H))
  refine by_total _ hz fun s t h => ?_
  have h1 : one s ∈ Degree G 0 := Finsupp.single_mem_supported _ _ (by omega : s.len = 0)
  have h2 : one t ∈ Degree H 0 := Finsupp.single_mem_supported _ _ (by omega : t.len = 0)
  rw [← rect_one,differential_rect,raw_zero h1,raw_zero h2]
  simp

theorem along_total (f : G → I) (g : H → J) {z : Box G H} (hz : z ∈ Total G H d) :
    along f g z ∈ Total I J d :=
  box_total (fun _ => send_degree _ (one_mem _)) (fun _ => send_degree _ (one_mem _)) hz

theorem differential_along (f : G → I) (g : H → J) (z : Box G H) :
    differential (along f g z) = along f g (differential z) := by
  rw [split_box z]
  simp only [along,map_sum,map_smul,← rect_one,differential_rect,box_rect,map_add,
    raw_send,parity_send]

theorem along_cell (f : G → I) (g : H → J) (s : Slat G) (t : Slat H) :
    along f g (cell s t) = cell (s.map f) (t.map g) := by
  rw [along,box_cell,send_one,send_one,rect_one]

variable [Group G] [Group H]

def normalize : Box G H →ₗ[ℚ] Box G H := boxMap N N

def boundary : Box G H →ₗ[ℚ] Box G H :=
  boxMap bd LinearMap.id + boxMap parity bd

theorem boundary_rect (x : Chain G) (y : Chain H) :
    boundary (rect x y) = rect (bd x) y + rect (parity x) (bd y) := by
  rw [boundary,LinearMap.add_apply,box_rect,box_rect,LinearMap.id_apply]

theorem normalize_rect (x : Chain G) (y : Chain H) : normalize (rect x y) = rect (N x) (N y) :=
  box_rect _ _ _ _

theorem normalize_cell (s : Slat G) (t : Slat H) :
    normalize (cell s t) = cell s.core t.core := by
  rw [← rect_one,normalize_rect,N_one,N_one,rect_one]

theorem normalize_total {z : Box G H} (hz : z ∈ Total G H d) :
    normalize z ∈ Total G H d :=
  box_total (fun _ => graded_le (N_graded (one_mem _)))
    (fun _ => graded_le (N_graded (one_mem _))) hz

theorem boundary_normalize (z : Box G H) :
    boundary (normalize z) = normalize (differential z) := by
  rw [split_box z]
  simp only [map_sum,map_smul,← rect_one,normalize_rect,differential_rect,boundary_rect,
    bd_N,parity_N,map_add]
  simp only [bd_eq]

theorem normalize_along (a : G) (b : H) (z : Box G H) :
    normalize (along (· * a) (· * b) z) = normalize z := by
  rw [split_box z]
  simp only [along,map_sum,map_smul,← rect_one,box_rect,normalize_rect,N_send]

theorem normalize_nat [Group I] [Group J] (f : G →* I) (g : H →* J) (z : Box G H) :
    normalize (boxMap (push f) (push g) z) = boxMap (push f) (push g) (normalize z) := by
  rw [split_box z]
  simp only [map_sum,map_smul,← rect_one,box_rect,normalize_rect,N_push]

#print axioms differential_rect
#print axioms differential_squared
#print axioms differential_total
#print axioms differential_zero
#print axioms along_total
#print axioms differential_along
#print axioms along_cell
#print axioms boundary_rect
#print axioms normalize_rect
#print axioms normalize_cell
#print axioms normalize_total
#print axioms boundary_normalize
#print axioms normalize_along
#print axioms normalize_nat

end WeightProof.Grid

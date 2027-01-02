import GridSign
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

/-!
Choose rational sections of the boundary maps, one degree at a time.
Only the resulting map on homology must be natural.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

namespace WeightProof.Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G]

theorem section_exists (G : Type) [Group G] (d : ℕ) :
    ∃ h : Chain G →ₗ[ℚ] Chain G, (∀ x, h x ∈ Graded G (d+1)) ∧
      ∀ x ∈ Boundary G d, bd (h x) = x := by
  let f := (bd (G := G)).comp (Graded G (d+1)).subtype
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let i := (LinearMap.range f).subtype
  refine ⟨(Graded G (d+1)).subtype.comp (g.comp i.leftInverse),fun x => (g _).prop,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  let t := f.rangeRestrict ⟨y,hy⟩
  have hh : i.leftInverse (i t) = t :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.range f).ker_subtype t
  change f (g (i.leftInverse (i t))) = i t
  rw [hh]
  exact congrArg Subtype.val (DFunLike.congr_fun hg t)

def sectionAt (G : Type) [Group G] (d : ℕ) := (section_exists G d).choose

def rise : Chain G →ₗ[ℚ] Chain G :=
  Finsupp.linearCombination ℚ fun s => sectionAt G s.len (one s)

theorem rise_degree {x : Chain G} (hx : x ∈ Degree G d) :
    rise x = sectionAt G d x := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h : s.len = d := (Finsupp.mem_supported _ _).mp hx hs
  rw [rise,one,Finsupp.linearCombination_single,one_smul]
  simp only [h,one]

theorem rise_graded {x : Chain G} (hx : x ∈ Degree G d) :
    rise x ∈ Graded G (d+1) := by
  rw [rise_degree hx]
  exact (section_exists G d).choose_spec.1 x

theorem rise_boundary {x : Chain G} (hx : x ∈ Boundary G d) : bd (rise x) = x := by
  rw [rise_degree (graded_le (boundary_le hx).1)]
  exact (section_exists G d).choose_spec.2 x hx

theorem bd_rise_bd (x : Chain G) : bd (rise (bd x)) = bd x := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  cases s with
  | tip a => rw [bd_eq (one (tip a)),raw_zero (one_mem (tip a))];simp
  | add a t =>
    have h : bd (one (add a t)) ∈ Boundary G t.len :=
      ⟨_,N_graded (one_mem (add a t)),bd_N _⟩
    rw [rise_boundary h]

def project : Chain G →ₗ[ℚ] Chain G := LinearMap.id - bd.comp rise - rise.comp bd

theorem project_eq (x : Chain G) : project x = x - bd (rise x) - rise (bd x) := rfl

theorem project_bd (x : Chain G) : project (bd x) = 0 := by
  rw [project_eq,bd_rise_bd,bd_bd,map_zero,sub_self,sub_zero]

theorem bd_project (x : Chain G) : bd (project x) = 0 := by
  rw [project_eq,map_sub,map_sub,bd_bd,bd_rise_bd,sub_zero,sub_self]

theorem project_graded {x : Chain G} (hx : x ∈ Graded G d) : project x ∈ Graded G d := by
  rw [project_eq]
  refine (Graded ..).sub_mem ((Graded ..).sub_mem hx (bd_graded (rise_graded (graded_le hx)))) ?_
  cases d with
  | zero =>
    rw [bd_eq,raw_zero (graded_le hx),map_zero,map_zero]
    exact zero_mem _
  | succ d => exact rise_graded (graded_le (bd_graded hx))

theorem project_cycle {x : Chain G} (hx : x ∈ Graded G d) : project x ∈ Cycle G d :=
  ⟨project_graded hx,bd_project x⟩

theorem cycle_project {x : Chain G} (hx : x ∈ Cycle G d) : x - project x ∈ Boundary G d := by
  refine ⟨_,rise_graded (graded_le hx.1),?_⟩
  rw [project_eq,show bd x = 0 from hx.2,map_zero,sub_zero,sub_sub_cancel]

theorem project_boundary {x : Chain G} (hx : x ∈ Boundary G d) : project x = 0 := by
  obtain ⟨y,_,rfl⟩ := hx
  exact project_bd _

#print axioms section_exists
#print axioms rise_degree
#print axioms rise_graded
#print axioms rise_boundary
#print axioms bd_rise_bd
#print axioms project_eq
#print axioms project_bd
#print axioms bd_project
#print axioms project_graded
#print axioms project_cycle
#print axioms cycle_project
#print axioms project_boundary

end WeightProof.Grid

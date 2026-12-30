module

public import Research.GridMarginals
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BeilinsonSoule.Grids

open Finsupp Submodule

abbrev Measure (X : Type*) := X →₀ ℚ

variable {X G : Type*}

def pt (x : X) : Measure X := single x 1

def total : Measure X →ₗ[ℚ] ℚ := linearCombination ℚ (fun _ => 1)

theorem total_point (x : X) : total (pt x) = 1 := by
  simp [total,pt,linearCombination_single]

variable [AddCommGroup G]

def diffPt (x : G) : Measure G := pt x - pt 0

theorem norm_diff : diffPt (0:G)=0 := sub_self _

theorem center_formula (m : Measure G) :
    linearCombination ℚ diffPt m = m - (total m) • pt 0 := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m n hm hn =>
    rw [map_add,hm,hn,map_add,add_smul]
    abel
  | single i c =>
    simp [total,pt,diffPt,linearCombination_single,smul_sub,smul_single]

theorem mass_space (m : Measure G) : m ∈ Mass diffPt ↔ total m = 0 := by
  constructor
  · intro hm
    unfold Mass at hm
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      simp [diffPt, total_point]
    | zero => simp
    | add x y _ _ hx hy => simp [hx,hy]
    | smul r x _ hx => simp [hx]
  · intro h
    unfold Mass
    rw [← range_linearCombination]
    exact ⟨m,by rw [center_formula,h,zero_smul,sub_zero]⟩

abbrev Arr (G : Type*) [AddCommGroup G] := {s : Table G // Bal s}

def blank : Arr G := ⟨0,by simp [Bal]⟩

def measures : Measure (Arr G) →ₗ[ℚ] Table (Measure G) :=
  linearCombination ℚ (fun s => law pt s.val)

theorem joint_atom (s : Arr G) : measures (pt s)=law pt s.val := by
  rw [measures,pt,linearCombination_single,one_smul]

theorem joint_center (m : Measure (Arr G)) :
    linearCombination ℚ (fun s : Arr G => law diffPt s.val) m =
    measures m - total m • law pt (0 : Table G) := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m n hm hn =>
    rw [map_add,hm,hn,map_add,map_add,add_smul]
    abel
  | single s c =>
    rw [linearCombination_single,measures,linearCombination_single,total,linearCombination_single]
    funext i j
    simp [law,diffPt,smul_sub]

theorem mass_one_criterion (A : Table (Measure G)) :
    (∃ m : Measure (Arr G), total m=1 ∧ measures m=A) ↔
      Compatible diffPt (A - law pt (0:Table G)) := by
  rw [← signed_marginals diffPt norm_diff,Reach,← range_linearCombination]
  constructor
  · rintro ⟨m,hm,rfl⟩
    exact ⟨m,by rw [joint_center,hm,one_smul]⟩
  · rintro ⟨m,hm⟩
    rw [joint_center] at hm
    refine ⟨m+(1-total m) • pt blank,?_,?_⟩
    · simp [total_point]
    · rw [map_add,map_smul,joint_atom,sub_smul,one_smul]
      change measures m+(law pt (0:Table G)-total m • law pt (0:Table G))=A
      calc
        _ = measures m-total m • law pt (0:Table G)+law pt (0:Table G) := by abel
        _ = A := by rw [hm,sub_add_cancel]

end BeilinsonSoule.Grids

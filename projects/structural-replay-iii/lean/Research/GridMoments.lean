module

public import Research.GridMeasures

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BeilinsonSoule.Grids

open Finsupp Submodule

universe u

variable {G : Type u} [AddCommGroup G]

def zeroMoment (m : Measure G) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℚ V] (f : G →+ V),
    linearCombination ℚ f m = 0

def universalLog : G →+ (Measure G ⧸ Quad diffPt) where
  toFun x := (Quad diffPt).mkQ (diffPt x)
  map_zero' := by rw [norm_diff,map_zero]
  map_add' x y := by
    have H : (Quad diffPt).mkQ (diffPt (x+y)-diffPt x-diffPt y) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (second diffPt x y)
    rw [map_sub,map_sub,sub_eq_zero,sub_eq_iff_eq_add] at H
    exact H.trans (add_comm _ _)

theorem log_formula (m : Measure G) :
    linearCombination ℚ universalLog m =
      (Quad diffPt).mkQ (m-total m • pt 0) := by
  rw [← center_formula]
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m n hm hn => rw [map_add,hm,hn,map_add,map_add]
  | single i c =>
    rw [linearCombination_single,linearCombination_single,map_smul]
    rfl

theorem quad_moment {m : Measure G} (hm : total m=0) :
    m ∈ Quad diffPt ↔ zeroMoment m := by
  constructor
  · intro h V _ _ f
    clear hm
    unfold Quad at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a,b⟩,rfl⟩ := hx
      simp only [diffPt,pt,map_sub,linearCombination_single,one_smul,map_zero,map_add]
      abel
    | zero => simp
    | add x y _ _ hx hy => simp [hx,hy]
    | smul r x _ hx => simp [hx]
  · intro h
    have H := h _ universalLog
    rw [log_formula,hm,zero_smul,sub_zero] at H
    exact (Submodule.Quotient.mk_eq_zero _).mp H

theorem remove_origin (m : Measure G) :
    zeroMoment (m - pt 0) ↔ zeroMoment m := by
  unfold zeroMoment
  simp only [map_sub,pt,linearCombination_single,map_zero,smul_zero,sub_zero]

theorem moment_line (A : I → Measure G) (h : ∀ i, total (A i)=1) :
    (∑ i, (A i-pt 0)) ∈ Quad diffPt ↔ zeroMoment (∑ i, A i) := by
  have H : total (∑ i, (A i-pt 0))=0 := by
    simp [map_sum,h,total_point]
  rw [quad_moment H]
  unfold zeroMoment
  simp only [map_sum,map_sub,pt,linearCombination_single,map_zero,smul_zero,sub_zero]

theorem joint_iff (A : Table (Measure G)) :
    (∃ m : Measure (Arr G), total m=1 ∧ measures m=A) ↔
      (∀ i j, total (A i j)=1) ∧ (∀ i, zeroMoment (∑ j, A i j)) ∧
        (∀ j, zeroMoment (∑ i, A i j)) := by
  rw [mass_one_criterion]
  simp only [Compatible,Pi.sub_apply,law,Pi.zero_apply,mass_space,map_sub,total_point,sub_eq_zero]
  constructor
  · rintro ⟨h,u,v⟩
    exact ⟨h,fun i => (moment_line (A i) (h i)).mp (u i),
      fun j => (moment_line (fun i => A i j) (fun i => h i j)).mp (v j)⟩
  · rintro ⟨h,u,v⟩
    exact ⟨h,fun i => (moment_line (A i) (h i)).mpr (u i),
      fun j => (moment_line (fun i => A i j) (fun i => h i j)).mpr (v j)⟩

end BeilinsonSoule.Grids

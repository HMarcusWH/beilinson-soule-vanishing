import GridCone

/-!
Comparison back to homogeneous bar chains, using the product of the
two first vertices as cone point.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

namespace WeightProof.Grid

variable {G H I J P Q : Type} {d p q : ℕ}

def back : ℕ → Box G H →ₗ[ℚ] Chain (G × H)
  | 0 => Finsupp.linearCombination ℚ fun a =>
    augBox (cell a.1 a.2) • one (tip (a.1.head,a.2.head))
  | d+1 => Finsupp.linearCombination ℚ fun a =>
    cone (a.1.head,a.2.head) (back d (differential (cell a.1 a.2)))

theorem back_zero (s : Slat G) (t : Slat H) :
    back 0 (cell s t) = augBox (cell s t) • one (tip (s.head,t.head)) := by
  rw [back,cell,Finsupp.linearCombination_single,one_smul]
  rfl

theorem back_succ (d : ℕ) (s : Slat G) (t : Slat H) :
    back (d+1) (cell s t) = cone (s.head,t.head) (back d (differential (cell s t))) := by
  rw [back,cell,Finsupp.linearCombination_single,one_smul]
  rfl

theorem back_degree {z : Box G H} (hz : z ∈ Total G H d) : back d z ∈ Degree _ d := by
  induction d generalizing z with
  | zero =>
    refine by_total _ hz fun s t _ => ?_
    rw [back_zero]
    exact (Degree ..).smul_mem _ (one_mem _)
  | succ d ih =>
    refine by_total _ hz fun s t h => ?_
    rw [back_succ]
    exact cone_degree _ (ih (differential_total (cell_total h)))

theorem aug_back (d : ℕ) (z : Box G H) :
    ε (back d z) = if d = 0 then augBox z else 0 := by
  cases d with
  | zero =>
    rw [split_box z]
    simp only [map_sum,map_smul,back_zero,ε_one,aug,Int.cast_one,smul_eq_mul,mul_one,ite_true]
  | succ d =>
    rw [split_box z]
    simp only [map_sum,map_smul,back_succ,ε_cone,smul_zero,Finset.sum_const_zero,Nat.succ_ne_zero,
      ite_false]

theorem back_differential {z : Box G H} (hz : z ∈ Total G H d) :
    raw (back d z) = back (d-1) (differential z) := by
  induction d generalizing z with
  | zero => rw [raw_zero (back_degree hz),differential_zero hz,map_zero]
  | succ d ih =>
    rw [split_box z]
    simp only [map_sum,map_smul,Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ht : a.1.len+a.2.len = d+1 := (Finsupp.mem_supported _ _).mp hz ha
    rw [back_succ,raw_cone,ih (differential_total (cell_total ht)),differential_squared,
      map_zero,map_zero,sub_zero,aug_back,aug_diff,ite_self,zero_smul,sub_zero]

theorem back_along (f : G → I) (g : H → J) (d : ℕ) (z : Box G H) :
    back d (along f g z) = send (Prod.map f g) (back d z) := by
  induction d generalizing z with
  | zero =>
    rw [split_box z]
    simp only [map_sum,map_smul,along_cell,back_zero,head_map,aug_cell,ε_one,
      aug_map,send_one,Slat.map,Prod.map_apply]
  | succ d ih =>
    rw [split_box z]
    simp only [map_sum,map_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [along_cell,back_succ,back_succ,head_map,head_map,← along_cell,differential_along,
      ih,send_cone]
    rfl

variable [Group G] [Group H]

theorem back_normalize (d : ℕ) (z : Box G H) :
    N (back d (normalize z)) = N (back d z) := by
  rw [split_box z]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : normalize (cell a.1 a.2) =
      along (· * a.1.head⁻¹) (· * a.2.head⁻¹) (cell a.1 a.2) := by
    rw [normalize_cell,core,core,tag,tag,along_cell]
  rw [h,back_along]
  exact congrArg (z a • ·) (N_send (back d (cell a.1 a.2)) (a.1.head⁻¹,a.2.head⁻¹))

#print axioms back_zero
#print axioms back_succ
#print axioms back_degree
#print axioms aug_back
#print axioms back_differential
#print axioms back_along
#print axioms back_normalize

end WeightProof.Grid

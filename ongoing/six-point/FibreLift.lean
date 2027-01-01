import FibreChain

/-!
Equivariance and a strict right inverse after normalization.
The support estimate counts independently chosen lifts of all vertices.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open WeightProof.Cone

namespace WeightProof.Fibre

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {φ : H →* G} [Fintype φ.ker]
  {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]


theorem tuple_push (h : Function.Surjective φ) (s : Slat G) :
    push φ (liftTuple h s) = one s := by
  induction s with
  | tip a =>
    rw [liftTuple,map_mean,← mean_const h a (one (tip a))]
    apply mean_congr
    intro b hb
    rw [push_one,Slat.map,hb]
  | add a s ih =>
    rw [liftTuple,map_mean,← mean_const h a (one (add a s))]
    apply mean_congr
    intro b hb
    change send φ (cone b _) = _
    rw [send_cone,hb,show send φ (liftTuple h s) = _ from ih,cone_one]

theorem lift_push (h : Function.Surjective φ) (x : Chain G) : push φ (lift h x) = x := by
  rw [expand x]
  simp only [map_sum,map_smul,lift_one,tuple_push]

theorem tuple_shift (h : Function.Surjective φ) (b : H) (s : Slat G) :
    liftTuple h (s.map (· * φ b)) = send (· * b) (liftTuple h s) := by
  induction s with
  | tip a =>
    rw [Slat.map,liftTuple,liftTuple,mean_right,map_mean]
    simp only [send_one,Slat.map]
  | add a s ih =>
    rw [Slat.map,liftTuple,liftTuple,mean_right,map_mean,ih]
    simp only [send_cone]

theorem lift_shift (h : Function.Surjective φ) (b : H) (x : Chain G) :
    lift h (send (· * φ b) x) = send (· * b) (lift h x) := by
  rw [expand x]
  simp only [map_sum,map_smul,send_one,lift_one,tuple_shift]

theorem lift_N (h : Function.Surjective φ) (x : Chain G) :
    N (lift h (N x)) = N (lift h x) := by
  apply through_N
  intro a
  obtain ⟨b,rfl⟩ := h a
  exact ⟨b,lift_shift h b⟩

theorem tuple_count (h : Function.Surjective φ) (s : Slat G) :
    (liftTuple h s).support.card ≤ Fintype.card φ.ker ^ (s.len+1) := by
  induction s with
  | tip a =>
    rw [liftTuple,len,pow_succ',pow_zero]
    exact mean_count h _ _ 1 fun _ => one_bound _
  | add a s ih =>
    rw [liftTuple,len,pow_succ']
    exact mean_count h _ _ _ fun b => (map_bound (add b) _).trans ih

theorem lift_count (h : Function.Surjective φ) {x : Chain G} (hx : x ∈ Degree G d) :
    (lift h x).support.card ≤ x.support.card * Fintype.card φ.ker ^ (d+1) := by
  have he : lift h x = ∑ s ∈ x.support, x s • liftTuple h s := by
    conv => lhs;rw [expand x]
    simp only [map_sum,map_smul,lift_one]
  rw [he]
  refine sum_bound _ _ _ fun s hs => (Finset.card_le_card Finsupp.support_smul).trans ?_
  have hd : s.len = d := (Finsupp.mem_supported _ _).mp hx hs
  rw [← hd]
  exact tuple_count h s

theorem lift_cycle (h : Function.Surjective φ) {x : Chain G} (hx : x ∈ Cycle G d) :
    ∃ z ∈ Cycle H d, push φ z = x ∧
      z.support.card ≤ x.support.card * Fintype.card φ.ker ^ (d+1) := by
  refine ⟨N (lift h x),⟨N_graded (lift_degree h (graded_le hx.1)),?_⟩,?_,
    (map_bound core _).trans (lift_count h (graded_le hx.1))⟩
  · change bd (N (lift h x)) = 0
    rw [bd_N,bd_eq,raw_lift,← lift_N h (raw x),← bd_eq,show bd x = 0 from hx.2,map_zero,map_zero]
  rw [← N_push,lift_push,N_eq hx.1]

theorem surj_of_finite_kernel {φ : H →* G} [Finite φ.ker] (h : Function.Surjective φ) (d : ℕ) :
    Function.Surjective (fwd d φ) := by
  let _ := Fintype.ofFinite φ.ker
  intro x
  obtain ⟨y,rfl⟩ := cl_surj d x
  obtain ⟨z,hz,he,_⟩ := lift_cycle h y.property
  refine ⟨cl d ⟨z,hz⟩,?_⟩
  rw [fwd_cl]
  exact congrArg (cl d) (Subtype.ext he)

#print axioms tuple_push
#print axioms lift_push
#print axioms tuple_shift
#print axioms lift_shift
#print axioms lift_N
#print axioms tuple_count
#print axioms lift_count
#print axioms lift_cycle
#print axioms surj_of_finite_kernel

end WeightProof.Fibre

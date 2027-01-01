import FibreMean

/-!
The average is independent at each vertex. It commutes with the raw
alternating boundary, including the augmentation term in the cone formula.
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


def liftTuple (h : Function.Surjective φ) : Slat G → Chain H
  | tip a => mean h a fun b => one (tip b)
  | add a s => mean h a fun b => cone b (liftTuple h s)

def lift (h : Function.Surjective φ) : Chain G →ₗ[ℚ] Chain H :=
  Finsupp.linearCombination ℚ (liftTuple h)

theorem lift_one (h : Function.Surjective φ) (s : Slat G) : lift h (one s) = liftTuple h s := by
  rw [lift,one,Finsupp.linearCombination_single,one_smul]

theorem liftTuple_degree (h : Function.Surjective φ) (s : Slat G) :
    liftTuple h s ∈ Degree H s.len := by
  induction s with
  | tip a =>
    rw [liftTuple]
    exact mean_degree h _ _ fun _ => Finsupp.single_mem_supported _ _ rfl
  | add a s ih =>
    rw [liftTuple]
    exact mean_degree h _ _ fun b => cone_degree b ih

theorem lift_degree (h : Function.Surjective φ) {x : Chain G} (hx : x ∈ Degree G d) :
    lift h x ∈ Degree H d := by
  refine by_support _ hx fun s (hs : s.len = d) => ?_
  rw [lift_one,← hs]
  exact liftTuple_degree h _

theorem lift_tip (h : Function.Surjective φ) (a : G) :
    lift h (one (tip a)) = mean h a fun b => one (tip b) := by rw [lift_one,liftTuple]

theorem lift_cone (h : Function.Surjective φ) (a : G) (x : Chain G) :
    lift h (cone a x) = mean h a fun b => cone b (lift h x) := by
  let L : Chain H →ₗ[ℚ] Chain H := mean h a cone
  have he (y : Chain H) : L y = mean h a fun b => cone b y := by
    simp only [L,mean,LinearMap.smul_apply,LinearMap.sum_apply]
  rw [← he,expand x]
  simp only [map_sum,map_smul,cone_one,lift_one]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [he,liftTuple]

theorem lift_eps (h : Function.Surjective φ) (x : Chain G) : ε (lift h x) = ε x := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  cases s with
  | tip a => rw [lift_tip,map_mean];simp only [ε_one,aug,mean_const]
  | add a s => rw [← cone_one,lift_cone,map_mean];simp only [ε_cone,mean_const]

theorem mean_sub (h : Function.Surjective φ) (a : G) (f g : H → V) :
    mean h a (fun b => f b - g b) = mean h a f - mean h a g := by
  simp only [mean,smul_sub,Finset.sum_sub_distrib]

theorem mean_smul (h : Function.Surjective φ) (a : G) (c : ℚ) (f : H → V) :
    mean h a (fun b => c • f b) = c • mean h a f := by
  simp only [mean,← Finset.smul_sum]
  exact smul_comm ..

theorem raw_tuple (h : Function.Surjective φ) (s : Slat G) :
    raw (lift h (one s)) = lift h (raw (one s)) := by
  induction s with
  | tip a =>
    have hm : one (tip a) ∈ Degree G 0 := Finsupp.single_mem_supported _ _ rfl
    rw [raw_zero (lift_degree h hm),raw_zero hm,map_zero]
  | add a s ih =>
    rw [← cone_one,lift_cone,map_mean]
    simp only [raw_cone,mean_sub,mean_const,mean_smul,lift_eps,ih,map_sub,map_smul,
      lift_cone,lift_tip]

theorem raw_lift (h : Function.Surjective φ) (x : Chain G) :
    raw (lift h x) = lift h (raw x) := by
  rw [expand x]
  simp only [map_sum,map_smul,raw_tuple]

#print axioms lift_one
#print axioms liftTuple_degree
#print axioms lift_degree
#print axioms lift_tip
#print axioms lift_cone
#print axioms lift_eps
#print axioms mean_sub
#print axioms mean_smul
#print axioms raw_tuple
#print axioms raw_lift

end WeightProof.Fibre

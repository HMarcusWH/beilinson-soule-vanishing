import GridBasic

/-!
Weight a tuple by its length. At minus one this is the sign in the
tensor differential. At two we will use the same operator on homogeneous
representatives for homology of an abelian group.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

namespace WeightProof.Grid

variable {G H I J P Q : Type} {d p q : ℕ}

def dilate (a : ℚ) : Chain G →ₗ[ℚ] Chain G :=
  Finsupp.linearCombination ℚ fun s => a^s.len • one s

def parity : Chain G →ₗ[ℚ] Chain G := dilate (-1)

theorem dilate_one (a : ℚ) (s : Slat G) : dilate a (one s) = a^s.len • one s := by
  rw [dilate,one,Finsupp.linearCombination_single,one_smul]
  rfl

theorem dilate_apply (a : ℚ) {x : Chain G} (hx : x ∈ Degree G d) :
    dilate a x = a^d • x := by
  rw [expand x,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h : s.len = d := (Finsupp.mem_supported _ _).mp hx hs
  rw [map_smul,dilate_one,h,smul_comm]

theorem parity_apply {x : Chain G} (hx : x ∈ Degree G d) : parity x = (-1 : ℚ)^d • x :=
  dilate_apply _ hx

theorem parity_degree {x : Chain G} (hx : x ∈ Degree G d) : parity x ∈ Degree G d := by
  rw [parity_apply hx]
  exact (Degree _ _).smul_mem _ hx

theorem dilate_send (a : ℚ) (f : G → H) (x : Chain G) :
    dilate a (send f x) = send f (dilate a x) := by
  rw [expand x]
  simp only [map_sum,map_smul,send_one,dilate_one,len_map]

theorem parity_send (f : G → H) (x : Chain G) :
    parity (send f x) = send f (parity x) := dilate_send _ _ _

theorem parity_cone (v : G) (x : Chain G) :
    parity (cone v x) = -cone v (parity x) := by
  rw [expand x]
  simp only [parity,map_sum,map_smul,cone_one,dilate_one,len,pow_succ,mul_neg_one,
    neg_smul,smul_neg,Finset.sum_neg_distrib]

theorem parity_raw (x : Chain G) : parity (raw x) = -raw (parity x) := by
  rw [expand x]
  simp only [map_sum,map_smul,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  cases s with
  | tip a => rw [parity_apply (one_mem _),map_smul,raw_zero (one_mem (tip a))]
             simp
  | add a t =>
    rw [parity_apply (raw_degree (one_mem _)),parity_apply (one_mem _),map_smul,len,
      Nat.add_sub_cancel,pow_succ,mul_neg_one,neg_smul,smul_neg,neg_neg]

theorem aug_raw (x : Chain G) : ε (raw x) = 0 := by
  rw [expand x,map_sum,map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [map_smul,map_smul]
  cases s with
  | tip a => rw [raw_zero (one_mem (tip a)),map_zero,smul_zero]
  | add a t =>
    rw [← cone_one,raw_cone,map_sub,map_sub,ε_cone,map_smul,ε_one,ε_one,aug]
    simp

theorem aug_send (f : G → H) (x : Chain G) : ε (send f x) = ε x := by
  rw [expand x]
  simp only [map_sum,map_smul,send_one,ε_one,aug_map]

theorem parity_aug (x : Chain G) : ε (parity x) = ε x := by
  rw [expand x]
  simp only [parity,map_sum,map_smul,dilate_one,ε_one]
  refine Finset.sum_congr rfl fun s _ => ?_
  cases s <;> simp [aug,len]

theorem parity_N [Group G] (x : Chain G) : parity (N x) = N (parity x) := by
  rw [expand x]
  simp only [parity,map_sum,map_smul,dilate_one,N_one,len_core]

theorem parity_bd [Group G] (x : Chain G) : parity (bd x) = -bd (parity x) := by
  rw [bd_eq,bd_eq,parity_N,parity_raw,map_neg]

#print axioms dilate_one
#print axioms dilate_apply
#print axioms parity_apply
#print axioms parity_degree
#print axioms dilate_send
#print axioms parity_send
#print axioms parity_cone
#print axioms parity_raw
#print axioms aug_raw
#print axioms aug_send
#print axioms parity_aug
#print axioms parity_N
#print axioms parity_bd

end WeightProof.Grid

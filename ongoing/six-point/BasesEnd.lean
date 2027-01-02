import BasesSeed

/-!
The extension of eventual evaluation commutes with every fixed finite group chain.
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


variable {v : EndMap F p} {e : EndValue} {z : List (Disc F d)}

def high (v : EndMap F p) (n m : ℕ) (K : List (Equipment F n p)) := glimpse v K m

omit [Group G] in
theorem finite_end (e : EndValue) (x : Chain G) (f : List G → ℕ → ℚ) :
    lin (fun K => e.atEnd (f K)) x = e.atEnd (fun m => lin (fun K => f K m) x) := by
  let t : Chain G →ₗ[ℚ] (ℕ → ℚ) := Finsupp.linearCombination ℚ (fun s => f (points s))
  have he : lin (fun K => e.atEnd (f K)) x = e.atEnd (t x) := by
    rw [expand x]
    simp only [map_sum,map_smul]
    exact Finset.sum_congr rfl fun s _ => by
      rw [lin_one,show t (one s) = f (points s) by
        unfold t; rw [Slat.one,Finsupp.linearCombination_single,one_smul]]
  rw [he]
  apply congrArg e.atEnd
  ext m
  rw [expand x]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
  exact Finset.sum_congr rfl fun s _ => by
    rw [lin_one,show t (one s) = f (points s) by
      unfold t; rw [Slat.one,Finsupp.linearCombination_single,one_smul]]

omit [Group G] in
theorem eval_same {f g : List G → ℚ} (x : Chain G) (hx : x ∈ Degree G d)
    (he : ∀ K : List G, K.length = d+1 → f K = g K) : lin f x = lin g x := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h : s.len = d := (Finsupp.mem_supported _ _).mp hx hs
  rw [lin_one,lin_one,he _ (by rw [points_size,h])]

theorem high_map (v : EndMap F p) (h : n ≤ m) :
    high v n m = (fun K => mix (gears F m p) (v m) (K.map (raiseGear F p h))) :=
  funext fun _ => dite_eq_left h

theorem eval_assemble (b : Maps (Disc F d)) (e : EndValue) (v : EndMap F p)
    (hb : ∀ n (K : List (Equipment F n p)), K.length = d+1 →
      b (display d (bundle F n p) K) = e.atEnd (glimpse v K))
    (x : Slat.Cycle (Equipment F n p) d) :
    lin (value (bundle F n p) b) x.val = e.atEnd (fun m => lin (high v n m) x.val) := by
  exact (eval_same x.val (graded_le x.property.1)
    (g := fun K => e.atEnd (glimpse v K)) fun K hk =>
      by rw [value,ite_eq_left hk,hb _ _ hk]).trans (finite_end e _ _)

#print axioms finite_end
#print axioms eval_same
#print axioms high_map
#print axioms eval_assemble

end WeightProof.Bases

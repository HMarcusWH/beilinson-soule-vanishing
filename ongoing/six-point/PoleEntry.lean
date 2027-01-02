import PoleSymbol

/-!
Block entries, their products and simultaneous finite-rank errors.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pole

open WeightProof.Socket WeightProof.Pass
variable {F : Type} [Field F]


open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]


abbrev Vec (F : Type) [Field F] (ι : Type) := ι → Polynomial F
abbrev Board (F : Type) [Field F] (ι : Type) := Module.End F (Vec F ι)

def ins (F : Type) [Field F] (i : ι) : Polynomial F →ₗ[F] Vec F ι :=
  LinearMap.single F (fun _ => Polynomial F) i

def pr (F : Type) [Field F] (i : ι) : Vec F ι →ₗ[F] Polynomial F :=
  LinearMap.proj i

omit [Fintype ι] in
theorem ins_apply (i : ι) (x : Polynomial F) (u : ι) :
    ins F i x u = if u = i then x else 0 := by
  change (Pi.single i x : ι → Polynomial F) u = _
  rw [Pi.single_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem pr_apply (i : ι) (x : Vec F ι) : pr F i x = x i := rfl

theorem ins_sum (x : Vec F ι) : ∑ i, ins F i (x i) = x := by
  funext u
  rw [Finset.sum_apply]
  simp [ins_apply]

def entry (w : Board F ι) (i j : ι) : Oper F :=
  (pr F i).comp (w.comp (ins F j))

omit [Fintype ι] in
theorem entry_apply (w : Board F ι) (i j : ι) (x : Polynomial F) :
    entry w i j x = w (ins F j x) i := rfl

omit [Fintype ι] in
theorem entry_one (i j : ι) : entry (1 : Board F ι) i j = if i=j then 1 else 0 := by
  apply LinearMap.ext
  intro x
  rw [entry_apply,Module.End.one_apply,ins_apply]
  split <;> rfl

omit [Fintype ι] in
theorem entry_add (u v : Board F ι) (i j : ι) :
    entry (u+v) i j = entry u i j + entry v i j := rfl

theorem entry_mul (u v : Board F ι) (i j : ι) :
    entry (u*v) i j = ∑ k, entry u i k * entry v k j := by
  apply LinearMap.ext
  intro x
  rw [entry_apply,Module.End.mul_apply,LinearMap.sum_apply]
  conv_lhs => rw [← ins_sum (v (ins F j x))]
  simp only [map_sum,Finset.sum_apply,Module.End.mul_apply,entry_apply]

theorem via_entries (w : Board F ι) :
    w = ∑ i, ∑ j, (ins F i).comp ((entry w i j).comp (pr F j)) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  conv_lhs => rw [← ins_sum (w x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.sum_apply]
  conv_lhs => rw [← ins_sum x]
  simp only [map_sum,Finset.sum_apply,LinearMap.comp_apply,pr_apply,entry_apply]

theorem tiny_entries {w : Board F ι} (h : ∀ i j, Tiny (entry w i j)) : Tiny w := by
  rw [via_entries w]
  exact tiny_sum _ fun i _ => tiny_sum _ fun j _ => tiny_post _ (tiny_pre (h i j) _)

#print axioms ins_apply
#print axioms pr_apply
#print axioms ins_sum
#print axioms entry_apply
#print axioms entry_one
#print axioms entry_add
#print axioms entry_mul
#print axioms via_entries
#print axioms tiny_entries

end WeightProof.Pole

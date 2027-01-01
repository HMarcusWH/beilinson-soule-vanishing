import NewtonDifference
import OneOperations
import FramePrimitive

/-!
An explicit representative of the primitive part. Rank nd and d terms per input term.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Newton

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}

open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

theorem size_sum {α : Type} (s : Finset α) (f : α → Bar F d n) (k : ℕ)
    (h : ∀ i ∈ s, size (f i) ≤ k) :
    size (∑ i ∈ s, f i) ≤ s.card * k := by
  change ((Cycle _ d).subtype (∑ i ∈ s, f i)).support.card ≤ _
  rw [map_sum]
  exact sum_bound s _ k h

def copyStep (F : Type) [Field F] (n d j : ℕ) :
    Bar F d n →ₗ[ℚ] Bar F d (n*d) :=
  if h : j < d then slope d (j+1) •
    ((OneCycle.pad (Nat.mul_le_mul_left n h)).comp (pushCycle d (repeatGL F n (j+1)))) else 0

def additive (F : Type) [Field F] (d n : ℕ) : Bar F d n →ₗ[ℚ] Bar F d (n*d) :=
  ∑ j ∈ Finset.range d, copyStep F n d j

theorem additive_size (x : Bar F d n) : size (additive F d n x) ≤ d * size x := by
  rw [additive,LinearMap.sum_apply]
  refine (size_sum _ _ (size x) ?_).trans (by rw [Finset.card_range])
  intro j hj
  rw [copyStep,dite_eq_left (Finset.mem_range.mp hj),LinearMap.smul_apply,LinearMap.comp_apply]
  exact (size_smul _ _).trans ((size_push _ _).trans (size_push _ _))

theorem additive_stable (hd : 0 < d) (x : Bar F d n) :
    stable F d (n*d) (additive F d n x) = includePrim F d (projected F d n x) := by
  rw [projected,LinearMap.comp_apply,project_spec hd,← slope_eq hd,additive,
    LinearMap.sum_apply,map_sum,slopeMap,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [copyStep,dite_eq_left (Finset.mem_range.mp hj),LinearMap.smul_apply,LinearMap.comp_apply,
    map_smul,stable_pad,LinearMap.smul_apply]
  exact congrArg (fun z => slope d (j+1) • z) (amplify_apply (j+1) (cl d x)).symm

theorem additive_primitive [Infinite F] (hd : 0 < d) (hn : 2 ≤ n) (x : Bar F d n) :
    ∃ a : Stage F d (n*d), a.val = cl d (additive F d n x) ∧
      ι (n*d) a = projected F d n x := by
  have ht : d < n*d := by nlinarith
  obtain ⟨a,ha⟩ := primitive_surj hd ht.le (projected F d n x)
  refine ⟨a,stable_inj hd ht ?_,ha⟩
  rw [← prim_apply,ha]
  exact (additive_stable hd x).symm

#print axioms size_sum
#print axioms additive_size
#print axioms additive_stable
#print axioms additive_primitive

end WeightProof.Newton

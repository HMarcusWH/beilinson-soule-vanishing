import NewtonWeights

/-!
Realize the weight extraction in rank at most max (d+1) (m choose d).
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

abbrev width (m i : ℕ) := Fintype.card (Set.powersetCard (Fin m) i)

def cap (m d : ℕ) := max (d+1) (m.choose d)

theorem width_eq (m i : ℕ) : width m i = m.choose i := by
  rw [width,← Nat.card_eq_fintype_card,Set.powersetCard.card,Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem width_le (hm : 2*d ≤ m) (hi : i ≤ d) : width m i ≤ cap m d := by
  rw [width_eq,cap]
  refine le_trans ?_ (le_max_right _ _)
  induction d,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    exact le_trans (ih (by omega)) (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem cap_gt (d m : ℕ) : d < cap m d :=
  show d+1 ≤ max (d+1) (m.choose d) from le_max_left _ _

def exteriorStep (F : Type) [Field F] (m d w i : ℕ) :
    Bar F d m →ₗ[ℚ] Bar F d (cap m d) :=
  if h : 2*d ≤ m ∧ i < d then factor d m w (i+1) •
    ((OneCycle.pad (width_le h.1 h.2)).comp (pushCycle d ((lambda m (i+1)).gl F))) else 0

def extractor (F : Type) [Field F] (m d w : ℕ) :
    Bar F d m →ₗ[ℚ] Bar F d (cap m d) :=
  ∑ i ∈ Finset.range d, exteriorStep F m d w i

theorem extractor_size (hm : 2*d ≤ m) (w : ℕ) (x : Bar F d m) :
    size (extractor F m d w x) ≤ d * size x := by
  rw [extractor,LinearMap.sum_apply]
  refine (size_sum _ _ (size x) ?_).trans (by rw [Finset.card_range])
  intro i hi
  rw [exteriorStep,dite_eq_left ⟨hm,Finset.mem_range.mp hi⟩,
    LinearMap.smul_apply,LinearMap.comp_apply]
  exact (size_smul _ _).trans ((size_push _ _).trans (size_push _ _))

theorem stable_test (ρ : PolyRep m n) {x : Bar F d m} {y : Stage F d m}
    (hy : y.val = cl d x) :
    stable F d n (pushCycle d (ρ.gl F) x) = includePrim F d (Stable.test ρ y) := by
  rw [Stable.test,LinearMap.comp_apply,prim_apply,coe_pfwd,hy,fwd_cl]
  rfl

theorem extractor_image [Infinite F] (hd : 0 < d) (hm : 2*d ≤ m) (w : ℕ)
    {x : Bar F d m} {y : Stage F d m} (hy : y.val = cl d x) :
    stable F d (cap m d) (extractor F m d w x) =
      includePrim F d (isolate (Integral.psi F d) w d (ι m y)) := by
  rw [← prescribed hd (by omega : d < m),extractor,LinearMap.sum_apply,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [exteriorStep,dite_eq_left ⟨hm,Finset.mem_range.mp hi⟩,
    LinearMap.smul_apply,LinearMap.comp_apply,map_smul,stable_pad,stable_test _ hy,map_smul]

#print axioms width_eq
#print axioms width_le
#print axioms cap_gt
#print axioms extractor_size
#print axioms stable_test
#print axioms extractor_image

end WeightProof.Newton

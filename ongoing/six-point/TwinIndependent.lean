import TwinPair

/-!
Independence of the two copies, established by evaluating a relation at the outer index.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Twin

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}


open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

open WeightProof.Newton


open Filter SixPoint.Elimination PatternTransfer AbelianGrowth Compact
local notation "UF" => Filter.hyperfilter ℕ
local notation "𝓤" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {R S : Type} [CommRing R] [CommRing S]


open WeightProof.FieldTest

variable {E K : Type} [Field E] [Field K] {T : Test r n}

open scoped TensorProduct

@[instance_reducible] def starAlg (F : Type) [Field F] : Algebra F (Star F) := (std F).toAlgebra
attribute [local instance] starAlg

theorem distinguish {ι : Type} {b : ι → Star F} (hb : LinearIndependent F b)
    (a : ι →₀ Star F)
    (h : ∑ i ∈ a.support, right F (a i) * left F (b i) = 0) : a = 0 := by
  have key := (@linearIndependent_iff' ι F (Star F) _ _ (starAlg F).toModule b).mp hb
  choose c hc using fun i => Residue.surjective (seq F) UF (a i)
  let t (i : ι) (j : ℕ) : Star F := std F (c i j) * b i
  have ht (i : ι) : Residue.φ (seq (Star F)) UF (t i) = right F (a i) * left F (b i) := by
    have eq : t i = inside F (c i) * constant (Star F) (b i) := rfl
    rw [eq,map_mul,← hc i]
    rfl
  have he : Residue.φ (seq (Star F)) UF (∑ i ∈ a.support, t i) = 0 := by
    simp only [map_sum,ht,h]
  rw [← map_zero (Residue.φ (seq (Star F)) UF), Residue.eq_iff] at he
  ext i
  by_cases hi : i ∈ a.support
  · rw [Finsupp.zero_apply,← hc i,← map_zero (Residue.φ (seq F) UF),Residue.eq_iff]
    refine he.mono fun j hj => ?_
    rw [Finset.sum_apply] at hj
    exact (key a.support (fun l => c l j) hj) i hi
  simp only [Finsupp.zero_apply]
  exact not_ne_iff.mp (fun h => hi (Finsupp.mem_support_iff.mpr h))

#print axioms distinguish

end WeightProof.Twin

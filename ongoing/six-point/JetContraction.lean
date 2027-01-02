import JetPowers

/-!
A contraction of an ideal accelerates precision. Each step costs one fixed chain, even over a nonreduced ring.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.AbelianGrowth WeightProof.PatternTransfer
open Filter SixPoint.Elimination
open scoped Classical

namespace WeightProof.Jets

local notation "UF" => Filter.hyperfilter ℕ
local notation "𝓤" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {d n m : ℕ}


variable {G : Type} [Group G] {s t c r : ℕ}

theorem difference {u v : Chain G} {q : ℚ} (hq : q ≠ 0)
    (hu : Filled d m u) (hv : Filled d c (u - q • v)) : Filled d (m+c) v := by
  obtain ⟨x,hx,he,hc⟩ := hu
  obtain ⟨y,hy,hf,hk⟩ := hv
  refine ⟨q⁻¹ • (x-y),(Graded G _).smul_mem _ ((Graded G _).sub_mem hx hy),?_,?_⟩
  · rw [map_smul,map_sub,he,hf,sub_sub_cancel,inv_smul_smul₀ hq]
  · exact (Finset.card_le_card Finsupp.support_smul).trans
      ((Finset.card_le_card Finsupp.support_sub).trans
       ((Finset.card_union_le x.support y.support).trans (Nat.add_le_add hc hk)))

variable {S : Type} [CommRing S] {I : Ideal S} {g : S →+* S}
    {z : Chain (SquareGL S n)} {q : ℚ}

theorem accelerate (hg : ∀ a ∈ I, g a ∈ I ^ r) (hst : t ≤ s*r)
    (h : At I z d m s) : At I (push (SquareGL.map g n) z) d m t := by
  have hc : Ideal.map g I ≤ I ^ r := Ideal.map_le_iff_le_comap.mpr hg
  have hl : Ideal.map g (I ^ s) ≤ I ^ t := by
    rw [Ideal.map_pow]
    refine (pow_le_pow_left' hc s).trans ?_
    rw [← pow_mul,Nat.mul_comm]
    exact Ideal.pow_le_pow_right hst
  let v := (test I t).comp g
  have hv : ∀ a ∈ I ^ s, v a = 0 := fun _ ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hl (Ideal.mem_map_of_mem _ ha))
  let f := Ideal.Quotient.lift (I ^ s) v hv
  have he : f.comp (test I s) = v := RingHom.ext fun _ => rfl
  have hu := reduce_cost (SquareGL.map f n) h
  unfold At
  rw [push_comp,he] at hu
  rw [push_comp]
  exact hu

theorem logarithmic (hg : ∀ a ∈ I, g a ∈ I ^ r) (hq : q ≠ 0)
    (h : At I z d m 1)
    (hu : ∀ t, At I (push (SquareGL.map g n) z - q • z) d c t)
    (k : ℕ) (ht : t ≤ r ^ k) : At I z d (m+k*c) t := by
  revert t
  induction k with
  | zero =>
    intro t ht
    simpa using descend_level I z (show t ≤ 1 by simpa using ht) h
  | succ k ih =>
    intro t ht
    rw [pow_succ] at ht
    have hh := accelerate hg ht (ih le_rfl)
    have hj := hu t
    unfold At at hj
    rw [map_sub,map_smul] at hj
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact difference hq hh hj

theorem frobenius_tower (p : ℕ) [ExpChar S p] (e : ℕ) (hq : q ≠ 0)
    (h : At I z d m 1)
    (hu : ∀ t, At I (push (SquareGL.map (iterateFrobenius S p e) n) z - q • z) d c t)
    (k : ℕ) (ht : t ≤ p ^ (e*k)) : At I z d (m+k*c) t := by
  rw [pow_mul] at ht
  exact logarithmic (fun a ha => by
    rw [iterateFrobenius_def]
    exact Ideal.pow_mem_pow ha _) hq h hu k ht

#print axioms difference
#print axioms accelerate
#print axioms logarithmic
#print axioms frobenius_tower

end WeightProof.Jets

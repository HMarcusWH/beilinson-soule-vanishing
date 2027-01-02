import JetUnit

/-!
Every power of the chosen maximal ideal has finite quotient. The proof lifts coefficients on a finite set of ideal generators.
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

variable {S : Type} [CommRing S]

theorem finite_step [IsNoetherianRing S] (I J : Ideal S)
    [Finite (S ⧸ I)] [Finite (S ⧸ J)] : Finite (S ⧸ (I * J)) := by
  obtain ⟨T,hT⟩ := IsNoetherian.noetherian J
  let a := Ideal.Quotient.mk I
  let b := Ideal.Quotient.mk J
  let u := Function.surjInv (show Function.Surjective a from Ideal.Quotient.mk_surjective)
  let v := Function.surjInv (show Function.Surjective b from Ideal.Quotient.mk_surjective)
  have ha (x) : a (u x) = x := Function.surjInv_eq _ _
  have hb (x) : b (v x) = x := Function.surjInv_eq _ _
  let f : (S ⧸ J) × (T → S ⧸ I) → S ⧸ (I*J) :=
    fun p => Ideal.Quotient.mk _ (v p.1 + ∑ t : T, u (p.2 t) * (t : S))
  apply Finite.of_surjective f
  intro y
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  have hz : z - v (b z) ∈ J := Ideal.Quotient.eq.mp (hb (b z)).symm
  have ht : Set.range (fun t : T => (t : S)) = (T : Set S) :=
    Subtype.range_coe
  have hx : z - v (b z) ∈ Submodule.span S (Set.range (fun t : T => (t : S))) := by
    rw [ht,hT]; exact hz
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hx
  refine ⟨(b z,fun t => a (c t)),?_⟩
  apply Ideal.Quotient.eq.mpr
  change v (b z) + (∑ t : T, u (a (c t))*t.val) - z ∈ I * J
  have hs : (∑ t : T, (u (a (c t)) - c t)*t.val) ∈ I*J := by
    refine (I*J).sum_mem fun t _ => Ideal.mul_mem_mul
      (Ideal.Quotient.eq.mp (ha _)) ?_
    rw [← hT]
    exact Submodule.subset_span t.prop
  simp only [sub_mul,Finset.sum_sub_distrib] at hs
  simp only [smul_eq_mul] at hc
  rw [hc] at hs
  convert hs using 1
  abel

theorem finite_power [IsNoetherianRing S] (I : Ideal S)
    [Finite (S ⧸ I)] (k : ℕ) : Finite (S ⧸ (I ^ k)) := by
  induction k with
  | zero =>
    rw [pow_zero,Ideal.one_eq_top]
    exact Finite.of_subsingleton
  | succ k ih =>
    rw [pow_succ]
    exact finite_step _ _

#print axioms finite_step
#print axioms finite_power

end WeightProof.Jets

import IncidenceChart

/-!
A fraction-field filling gives a smooth presentation using one extra denominator coordinate.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.AbelianGrowth WeightProof.PatternTransfer
open Filter SixPoint.Elimination
open scoped Classical

open Matrix MvPolynomial

namespace WeightProof.Incidence

variable {S : Type} [CommRing S] {I : Ideal S} {k d m n : ℕ}
variable {ι κ μ : Type} {x a h : ι → S}


open WeightProof.Jets

def SmoothWitness (z : Chain (SquareGL S n)) (d : ℕ) :=
  ∃ (I : Ideal S), I.IsMaximal ∧
    ∃ (e c b : ℕ) (p : Fin c → MvPolynomial (Fin e) S)
      (B : Matrix (Fin b) (Fin c) (MvPolynomial (Fin e) S)) (a : Fin e → S)
      (U : Matrix (Fin e) (Fin c) S) (V : Matrix (Fin c) (Fin b) S),
    B *ᵥ p = 0 ∧
    (∀ i, Deep I ((1 - linearization p a * U - V * rows B a : Matrix (Fin c) (Fin c) S) i)) ∧
    Deep I (values p a) ∧ push (SquareGL.map (base p) n) z ∈ Boundary _ d

def inverseChart (b : S) : Fin 1 → MvPolynomial (Fin 1) S :=
  fun _ => MvPolynomial.C b * X 0 - 1

theorem inverse_unit (b : S) : IsUnit (base (inverseChart b) b) := by
  let p := inverseChart b
  let c := Ideal.Quotient.mk (relations p)
  have he : c (p 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self _))
  change c (MvPolynomial.C b * X 0 - 1) = 0 at he
  rw [map_sub,map_one,map_mul,sub_eq_zero] at he
  have hu : IsUnit (base p b * c (X 0)) := by
    change IsUnit (c (MvPolynomial.C b) * c (X 0))
    rw [he]
    exact isUnit_one
  exact isUnit_of_mul_isUnit_left hu

theorem open_chart {b w : S} {z : Chain (SquareGL S n)} (hI : I.IsMaximal)
    (hw : b*w-1 ∈ I) (ho : Works z d m b) : SmoothWitness z d := by
  refine ⟨I,hI,1,1,0,inverseChart b,0,fun _ => w, Matrix.of (fun _ _ => w),0,?_,?_,?_,?_⟩
  · simp
  · intro i j
    have h : 1 - b*w ∈ I := by
      rw [← neg_sub]
      exact I.neg_mem hw
    fin_cases i
    fin_cases j
    simpa [linearization, Matrix.mul_apply, inverseChart, pderiv_mul] using h
  · intro i
    simpa [values,inverseChart] using hw
  obtain ⟨v,hv,he,_⟩ := ho _ _ (inverse_unit b)
  exact ⟨v,hv,he⟩

theorem of_generic [IsDomain S] [Algebra.FiniteType ℤ S]
    {z : Chain (SquareGL S n)}
    (h : push (SquareGL.map (algebraMap S (FractionRing S)) n) z ∈ Boundary _ d) :
    SmoothWitness z d := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨b,hb,ho⟩ := spread (m := v.support.card) (d := d) (L := FractionRing S) z
    ⟨v,hv,he,le_rfl⟩
  let _ := int_jacobson
  let _ : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := ℤ)
  obtain ⟨I,hI,hi⟩ := misses hb
  let _ := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective ((f b)⁻¹)
  have hn : f b ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hi
  refine open_chart (w := w) hI ?_ ho
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,map_mul,map_one,hw]
  exact sub_eq_zero.mpr (mul_inv_cancel₀ hn)

#print axioms inverse_unit
#print axioms open_chart
#print axioms of_generic

end WeightProof.Incidence

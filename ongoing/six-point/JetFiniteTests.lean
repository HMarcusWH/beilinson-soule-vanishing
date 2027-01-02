import JetExclusion

/-!
A bounded cost locus dense on finite commutative rings is enough. A failure forces every bounded-cost map to kill a common nonzero coefficient.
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


open WeightProof.FieldTest Bounded WeightProof.BoundaryDegree

variable {S : Type} [CommRing S] [IsDomain S] [Algebra.FiniteType ℤ S]

/-- Every nonzero element can be retained in some finite field at one fixed cost. -/
def Dense (z : Chain (SquareGL S n)) (d : ℕ) : Prop :=
  ∃ m : ℕ, ∀ b : S, b ≠ 0 → ∃ (L : Type) (_ : Field L) (_ : Finite L) (a : S →+* L),
    a b ≠ 0 ∧ Filled d m (push (SquareGL.map a n) z)

theorem dense_of_generic (z : Chain (SquareGL S n))
    (h : push (SquareGL.map (algebraMap S (FractionRing S)) n) z ∈ Boundary _ d) :
    Dense z d := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨u,hu,ho⟩ := spread (m := v.support.card) (d := d) (L := FractionRing S) z
    ⟨v,hv,he,le_rfl⟩
  refine ⟨v.support.card,fun b hb => ?_⟩
  let _ := int_jacobson
  let _ : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := ℤ)
  obtain ⟨I,hI,hi⟩ := misses (mul_ne_zero hu hb)
  let _ := Ideal.Quotient.field I
  have hf := @finite_field (S ⧸ I) _ (Algebra.FiniteType.quotient ℤ I)
  have he' : Ideal.Quotient.mk I (u*b) ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hi
  rw [map_mul] at he'
  have hb' : Ideal.Quotient.mk I b ≠ 0 := fun h => he' (by rw [h,mul_zero])
  have hu' : Ideal.Quotient.mk I u ≠ 0 := fun h => he' (by rw [h,zero_mul])
  exact ⟨_,inferInstance,hf,_,hb',ho _ (Ideal.Quotient.mk I) (isUnit_iff_ne_zero.mpr hu')⟩

theorem generic_of_dense {F : Type} [Field F] [IsAlgClosed F] {a : S →+* F}
    (ha : Function.Injective a) (z : Chain (SquareGL S n)) (h : Dense z d) :
    push (SquareGL.map a n) z ∈ Boundary _ d := by
  have : Countable S := finite_type_countable
  obtain ⟨m,hm⟩ := h
  by_cases hg : Filled d m (push (SquareGL.map a n) z)
  · obtain ⟨v,hv,he,_⟩ := hg
    exact ⟨v,hv,he⟩
  obtain ⟨b,hb,hx⟩ := exclusion ha z hg
  obtain ⟨L,_,_,f,hf,ht⟩ := hm b hb
  exact False.elim (hf (hx L f ht))

variable {r : ℕ} {T : Test r n}

def DenseTest (T : Test r n) (d : ℕ) : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra.FiniteType ℤ A],
    ∀ x ∈ Cycle (special A r) d, Dense (T.out A x) d

theorem dense_of_fields (h : Universal T d) : DenseTest T d := by
  intro A _ _ _ x hx
  apply dense_of_generic
  rw [Test.commute]
  exact h _ _ (push_cycle _ hx)

theorem fields_of_dense (h : DenseTest T d) : Closures T d := by
  intro K _ _ x hx
  obtain ⟨A,ar,ad,af,a,ha,y,hy,he,_⟩ := model x hx
  have hg := generic_of_dense ha _ (h A y hy)
  rwa [Test.commute,he] at hg

theorem dense_iff : BeilinsonSoule ↔ Require DenseTest :=
  ⟨fun h => require_map (fun _ hu => dense_of_fields hu) (universal h),
   fun h => of_closures (require_map (fun _ hu => fields_of_dense hu) h)⟩

#print axioms dense_of_generic
#print axioms generic_of_dense
#print axioms dense_of_fields
#print axioms fields_of_dense
#print axioms dense_iff

end WeightProof.Jets

import JetFields

/-!
Extract a field of definition from a single faithful sequence of tests. Variables in the target can be nilpotent, and may cease to be nilpotent in the product.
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

variable {S F E : Type} [CommRing S] [IsDomain S] [Field F] [Field E]

theorem field_point {R : Type} [CommRing R] (f : S →+* R)
    (hf : Function.Injective f) :
    ∃ (L : Type) (_ : Field L) (g : R →+* L), Function.Injective (g.comp f) := by
  let T := (nonZeroDivisors S).map f
  have hd : Disjoint ((⊥ : Ideal R) : Set R) (T : Set R) := by
    refine Set.disjoint_left.mpr ?_
    rintro a ha ⟨x,hx,rfl⟩
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hx) (hf
      ((Ideal.mem_bot.mp ha).trans (map_zero f).symm))
  obtain ⟨P,hP,_,hdis⟩ := Ideal.exists_le_prime_disjoint ⊥ T hd
  let b := Ideal.Quotient.mk P
  let g := algebraMap (R ⧸ P) (FractionRing (R ⧸ P))
  refine ⟨_,inferInstance,g.comp b,?_⟩
  intro x y he
  have hxy : b (f (x-y)) = 0 := by
    rw [map_sub,map_sub]
    exact sub_eq_zero.mpr (IsFractionRing.injective _ _ he)
  by_contra hn
  exact Set.disjoint_left.mp hdis (Ideal.Quotient.eq_zero_iff_mem.mp hxy)
    ⟨x-y,mem_nonZeroDivisors_iff_ne_zero.mpr (sub_ne_zero.mpr hn),rfl⟩

theorem to_generic {R : Type} [CommRing R] [IsAlgClosed F] {f : S →+* F} {e : S →+* R}
    (hf : Function.Injective f) (he : Function.Injective e)
    (z : Chain (SquareGL S n)) (h : Filled d m (push (SquareGL.map e n) z)) :
    Filled d m (push (SquareGL.map f n) z) := by
  obtain ⟨L,hL,g,hg⟩ := field_point e he
  apply field_cost hf hg
  rw [← push_comp]
  exact reduce_cost _ h

variable (R : ℕ → Type) [∀ i, CommRing (R i)]

def Detects (f : ∀ i, S →+* R i) : Prop :=
  ∀ x : S, x ≠ 0 → ∀ᶠ i in atTop, f i x ≠ 0

omit [IsDomain S] in
theorem injective_diagonal (f : ∀ i, S →+* R i) (h : Detects R f) :
    Function.Injective (diagonal R f) := by
  intro x y he
  by_contra hn
  have hxy : ∀ᶠ i in 𝓤, f i x = f i y := (eq_iff R UF _ _).mp he
  have hd : ∀ᶠ i in 𝓤, f i (x-y) ≠ 0 :=
    (h _ (sub_ne_zero.mpr hn)).filter_mono (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)
  obtain ⟨i,hi,hne⟩ := (hxy.and hd).exists
  exact hne (by rw [map_sub,hi,sub_self])

#print axioms field_point
#print axioms to_generic
#print axioms injective_diagonal

end WeightProof.Jets

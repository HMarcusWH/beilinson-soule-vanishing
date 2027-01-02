import JetPrime

/-!
One cofinal sequence of arbitrary rings suffices to reflect the exact cost and the rank of a filling to any algebraically closed generic field.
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

variable {R : ℕ → Type} [∀ i, CommRing (R i)] {f : ∀ i, S →+* R i}

/-- Only one point of each arbitrarily high precision is needed. No transition maps or compatibility of the fillings are required. -/
theorem cofinal_cost [IsAlgClosed F] {a : S →+* F} (ha : Function.Injective a)
    (hf : Detects R f) (z : Chain (SquareGL S n))
    (h : ∃ᶠ i in atTop, Filled d m (push (SquareGL.map (f i) n) z)) :
    Filled d m (push (SquareGL.map a n) z) := by
  choose t ht hc using frequently_atTop.mp h
  let L (i : ℕ) := R (t i)
  let u (i : ℕ) : S →+* L i := f (t i)
  have he : Detects L u := by
    intro x hx
    obtain ⟨i,hi⟩ := eventually_atTop.mp (hf x hx)
    exact eventually_atTop.mpr ⟨i,fun j hj => hi (t j) (hj.trans (ht j))⟩
  apply to_generic ha (injective_diagonal L u he)
  exact product_cost _ _ z (Eventually.of_forall hc)

theorem eventual_failure [IsAlgClosed F] {a : S →+* F} (ha : Function.Injective a)
    (hf : Detects R f) (z : Chain (SquareGL S n))
    (h : ¬Filled d m (push (SquareGL.map a n) z)) :
    ∀ᶠ i in atTop, ¬Filled d m (push (SquareGL.map (f i) n) z) :=
  by_contra fun hn => h (cofinal_cost ha hf z hn)

theorem diverges [IsAlgClosed F] {a : S →+* F} (ha : Function.Injective a)
    (hf : Detects R f) (z : Chain (SquareGL S n))
    (h : push (SquareGL.map a n) z ∉ Boundary _ d) (m : ℕ) :
    ∀ᶠ i in atTop, ¬Filled d m (push (SquareGL.map (f i) n) z) := by
  apply eventual_failure ha hf
  rintro ⟨v,hv,he,_⟩
  exact h ⟨v,hv,he⟩

#print axioms cofinal_cost
#print axioms eventual_failure
#print axioms diverges

end WeightProof.Jets

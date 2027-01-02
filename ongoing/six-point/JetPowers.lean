import JetFinite
import Mathlib.RingTheory.Filtration

/-!
One fixed maximal ideal and arbitrarily high powers. Neither the support nor the coefficients have to agree between levels.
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


variable {S : Type} [CommRing S] [IsDomain S]

abbrev levels (I : Ideal S) (k : ℕ) := S ⧸ (I ^ k)

def At (I : Ideal S) (z : Chain (SquareGL S n)) (d m k : ℕ) : Prop :=
  Filled d m (push (SquareGL.map (test I k) n) z)

omit [IsDomain S] in
theorem descend_level (I : Ideal S) (z : Chain (SquareGL S n)) {s t : ℕ}
    (hst : s ≤ t) (h : At I z d m t) : At I z d m s := by
  let f := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) hst)
  have he : f.comp (test I t) = test I s :=
    RingHom.ext fun x => Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right (I := I) hst) x
  have hh := reduce_cost (SquareGL.map f n) h
  rw [push_comp,he] at hh
  exact hh

theorem detects_powers [IsNoetherianRing S] {I : Ideal S} (hi : I ≠ ⊤) :
    Detects (levels I) (test I) := by
  intro x hx
  have ht : x ∉ ⨅ k : ℕ, I ^ k := by
    rwa [Ideal.iInf_pow_eq_bot_of_isDomain I hi,Ideal.mem_bot]
  rw [Ideal.mem_iInf,not_forall] at ht
  obtain ⟨k,hk⟩ := ht
  refine eventually_atTop.mpr ⟨k,fun i hi he => ?_⟩
  exact hk (Ideal.pow_le_pow_right hi (Ideal.Quotient.eq_zero_iff_mem.mp he))

theorem reflect_powers [IsNoetherianRing S] {I : Ideal S} (hi : I ≠ ⊤)
    {F : Type} [Field F] [IsAlgClosed F] {a : S →+* F} (ha : Function.Injective a)
    (z : Chain (SquareGL S n)) (h : ∃ᶠ t in atTop, At I z d m t) :
    Filled d m (push (SquareGL.map a n) z) :=
  cofinal_cost ha (detects_powers hi) z h

def OneTower (z : Chain (SquareGL S n)) (d : ℕ) : Prop :=
  ∃ (I : Ideal S), I.IsMaximal ∧ (∀ t, Finite (levels I t)) ∧
    ∃ m : ℕ, ∃ᶠ t in atTop, At I z d m t

theorem tower_of_generic [Algebra.FiniteType ℤ S]
    (z : Chain (SquareGL S n))
    (h : push (SquareGL.map (algebraMap S (FractionRing S)) n) z ∈ Boundary _ d) :
    OneTower z d := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨b,hb,hopen⟩ := spread (m := v.support.card) (d := d) (L := FractionRing S) z
    ⟨v,hv,he,le_rfl⟩
  obtain ⟨I,hI,hf,hu⟩ := closed_point hb
  let _ := Algebra.FiniteType.isNoetherianRing ℤ S
  exact ⟨I,hI,finite_power I,_,(Eventually.of_forall
    fun t => hopen _ (test I t) (hu t)).frequently⟩

#print axioms descend_level
#print axioms detects_powers
#print axioms reflect_powers
#print axioms tower_of_generic

end WeightProof.Jets

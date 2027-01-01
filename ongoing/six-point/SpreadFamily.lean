import SpreadCode
import SpreadSelect

/-!
One nonconstant class gives a linearly independent continuum at the same input support budget, by taking subsequences of the same chain.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Spread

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

open WeightProof.Twin

def Value (T : Test r n) (F : Type) [Field F] (d : ℕ) :=
  (Boundary (SquareGL F n) d).mkQ.comp (T.out F)

theorem value_zero (x : Chain (special F r)) :
    Value T F d x = 0 ↔ T.out F x ∈ Boundary _ d := Submodule.Quotient.mk_eq_zero _

theorem limit_sum (x : Path → Chain (special (ℕ → F) r)) (s : Finset Path) (c : Path → ℚ)
    (h : ∑ a ∈ s, c a • Value T (Twin.Star F) d (push (reduceAt (seq F) r) (x a)) = 0) :
    ∃ k : ℕ, ∀ᶠ i in 𝓤, Filled d k (∑ a ∈ s, c a • Out T (x a) i) := by
  let z := ∑ a ∈ s, c a • T.out _ (x a)
  have he : push (QuotientMap (seq F) n) z ∈ Boundary _ d := by
    apply (Submodule.Quotient.mk_eq_zero (Boundary _ d)).mp
    change (Boundary _ d).mkQ (push (QuotientMap (seq F) n) z) = 0
    unfold z
    simp only [map_sum,map_smul,QuotientMap,T.commute]
    exact h
  obtain ⟨y,hy,ey⟩ := he
  refine ⟨y.support.card,?_⟩
  have hh := transfer (seq F) z (d := d) (k := y.support.card) ⟨y,hy,ey,le_rfl⟩
  simpa only [z,map_sum,map_smul,Out] using hh

def Many (T : Test r n) (F : Type) [Field F] (d m : ℕ) : Prop :=
  ∃ x : Path → Chain (special F r), (∀ a, x a ∈ Cycle _ d ∧ (x a).support.card ≤ m) ∧
    LinearIndependent ℚ (fun a => Value T F d (x a))

theorem continuum {x : Chain (special (Twin.Star F) r)} (hx : x ∈ Cycle _ d)
    (hn : diff (T.out _ x) ∉ Boundary _ d) : Many T (Twin.Star F) d x.support.card := by
  obtain ⟨X,hX,cX,f,D,valid,esc⟩ := select hx hn
  obtain ⟨g,hg,hsep⟩ := codes
  let y (a : Path) := rearrange X (f ∘ g a)
  refine ⟨fun a => push (reduceAt (seq F) r) (y a),?_,?_⟩
  · intro a
    refine ⟨valid_limit (push_graded _ hX) (valid_rearrange _ fun i => valid _),
      (push_cost _ _).trans ((push_cost _ _).trans cX)⟩
  apply linearIndependent_iff'.mpr
  intro s c he
  obtain ⟨k,hk⟩ := limit_sum (T := T) (d := d) y s c he
  have hlarge : ∀ᶠ i in 𝓤, k ≤ i :=
    (eventually_ge_atTop _).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨i,hi,hs,hh⟩ := ((hsep s).and (hlarge.and hk)).exists
  simp only [y,out_rearrange,Function.comp_apply] at hh
  exact escapes_linear esc hi (fun a _ => hs.trans (hg a i)) c hh

#print axioms value_zero
#print axioms limit_sum
#print axioms continuum

end WeightProof.Spread

import SpreadRows

/-!
Nontrivial dependencies transfer through ultraproducts with no increase of the filling budget. Rational coefficients may vary with the coordinate.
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

variable {α : Type} [Fintype α]

def Relation (d k : ℕ) (u : α → Chain G) : Prop :=
  ∃ c : α → ℚ, c ≠ 0 ∧ Filled d k (∑ a, c a • u a)

theorem reflect_relation {A : ℕ → Type} [∀ i, Group (A i)] (q : G →* H) (p : ∀ i, G →* A i)
    (h : ∀ x y, q x = q y ↔ ∀ᶠ i in 𝓤, p i x = p i y)
    (surj : ∀ a : ∀ i, A i, ∃ g : G, ∀ i, p i g = a i)
    (u : α → Chain G) (hf : ∀ᶠ i in 𝓤, Relation d k (fun a => push (p i) (u a))) :
    Relation d k (fun a => push q (u a)) := by
  let hit := fun i => Relation d k (fun a => push (p i) (u a))
  have ex (i : ℕ) : ∃ v ∈ Graded (A i) (d+1), v.support.card ≤ k ∧
      (hit i → ∃ c : α → ℚ, c ≠ 0 ∧ bd v = ∑ a, c a • push (p i) (u a)) := by
    by_cases hw : hit i
    · obtain ⟨c,hc,v,hv,he,hk⟩ := hw
      exact ⟨v,hv,hk,fun _ => ⟨c,hc,he⟩⟩
    exact ⟨0,zero_mem _,by simp,fun ht => (hw ht).elim⟩
  choose v hv hc he using ex
  obtain ⟨T,V,hV⟩ := lift_family p surj v hv hc
  obtain ⟨D,hD⟩ := image_on bd T
  let S := Finset.univ.biUnion fun a => (u a).support
  have l : On D ≤ On (D ∪ S) := Finsupp.supported_mono Finset.subset_union_left
  have r (a : α) : u a ∈ On (D ∪ S) := by
    apply (Finsupp.mem_supported _ _).mpr
    exact fun _ hx => Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨a,Finset.mem_univ _,hx⟩))
  obtain ⟨i,hi,hu,hh⟩ := ((eventually_push q p h (D ∪ S)).and ((limit_cost q p h T).and hf)).exists
  obtain ⟨c,hc',ec⟩ := he i hh
  obtain ⟨h₁,h₂,h₃⟩ := hV i
  have hm := hu _ h₂
  rw [h₃] at hm
  refine ⟨c,hc',_,push_graded q h₁,?_,hm.trans (hc i)⟩
  have hz : (∑ a, c a • u a) ∈ On (D ∪ S) :=
    (On _).sum_mem fun a _ => (On _).smul_mem _ (r a)
  have heq := (hi _ ((On _).sub_mem (l (hD _ h₂)) hz)).mpr (by
    simp only [map_sub,map_sum,map_smul,← bd_push,h₃,ec,sub_self])
  simpa only [map_sub,map_sum,map_smul,← bd_push,sub_eq_zero] using heq

theorem limit_relation (A : ℕ → Type) [∀ i, Field (A i)]
    (u : α → Chain (special (∀ i, A i) r))
    (hf : ∀ᶠ i in 𝓤, Relation d k (fun a =>
        push (Growth.inc (A i) n) (T.out _ (push (sampleAt A r i) (u a))))) :
    Relation d k (fun a =>
      push (SquareGL.map (embedding A) n) (T.out _ (push (reduceAt A r) (u a)))) := by
  simp only [reduceAt,← T.commute,← residue_push]
  refine reflect_relation (QuotientMap (Closures A) n) (Ev (Closures A) n)
    (Residue.map_eq_iff (Closures A) UF n) (Residue.glue (Closures A) n) _ ?_
  simp only [ev_push]
  simpa only [Ev,T.commute,sampleAt] using hf

#print axioms reflect_relation
#print axioms limit_relation

end WeightProof.Spread

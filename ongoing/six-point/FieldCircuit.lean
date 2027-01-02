import FieldProblem

/-!
Only integral circuits on the input group need a support estimate. Fillings may use matrices over the algebraic closure of the finite field.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.FieldTest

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

theorem combine {α : Type} (s : Finset α) (y : α → Chain H) (f : α → ℚ)
    (hy : ∀ i ∈ s, Filled d k (y i)) :
    Filled d (s.card*k) (∑ i ∈ s, f i • y i) := by
  have hex (i : α) : ∃ t ∈ Graded H (d+1), t.support.card ≤ k ∧
      (i ∈ s → bd t = f i • y i) := by
    by_cases hi : i ∈ s
    · obtain ⟨u,hu,he,hk⟩ := hy i hi
      exact ⟨f i • u,(Graded ..).smul_mem _ hu,(Finset.card_le_card
        Finsupp.support_smul).trans hk,fun _ => by rw [map_smul,he]⟩
    exact ⟨0,zero_mem _,by simp,fun h => (hi h).elim⟩
  choose t ht hc he using hex
  refine ⟨∑ i ∈ s, t i,(Graded ..).sum_mem fun i _ => ht i,?_,sum_bound s _ k (fun i _ => hc i)⟩
  rw [map_sum]
  exact Finset.sum_congr rfl he

theorem integral (hd : 0 < d) (L : Chain G →ₗ[ℚ] Chain H)
    (h : ∀ x ∈ Cycle G d, IntegralCircuit d m x → Filled d k (L x))
    {x : Chain G} (hx : x ∈ Cycle G d) (hm : x.support.card ≤ m) :
    Filled d (m*k) (L x) := by
  cases d with
  | zero => omega
  | succ d =>
    have hh : (0 : Chain G).support.card + (0 : Chain (G × G)).support.card +
        x.support.card ≤ m := by simpa using hm
    obtain ⟨s,g,f,hs,hg,he⟩ := decompose_inside ((unused _).mpr hx) hh
    have e : x = ∑ i ∈ s, f i • (g i).2.2 := by
      simpa only [Prod.snd_sum,Prod.smul_snd] using congrArg (fun t => t.2.2) he
    have hc (i) (hi : i ∈ s) : Filled (d+1) k (L (g i).2.2) := by
      obtain ⟨hw,h₁,h₂,_⟩ := hg i hi
      have e₁ : (g i).1 = 0 := Finsupp.support_eq_empty.mp (Finset.Subset.antisymm
        (by simpa only [Finsupp.support_zero] using h₁) (Finset.empty_subset _))
      have e₂ : (g i).2.1 = 0 := Finsupp.support_eq_empty.mp (Finset.Subset.antisymm
        (by simpa only [Finsupp.support_zero] using h₂) (Finset.empty_subset _))
      have ee : g i = (0,0,(g i).2.2) := Prod.ext e₁ (Prod.ext e₂ rfl)
      rw [ee] at hw
      obtain ⟨hz,hg'⟩ := ordinary hw
      exact h _ hz hg'
    obtain ⟨u,hu,eu,ku⟩ := combine s (fun i => L (g i).2.2) f hc
    exact ⟨u,hu,by rw [e,map_sum];simp only [map_smul];exact eu,
      ku.trans (Nat.mul_le_mul_right k hs)⟩

def Limited (T : Test r n) (d m : ℕ) : Prop :=
  ∃ k, ∀ (F : Type) [Field F] [Finite F] x, x ∈ Cycle (special F r) d →
    IntegralCircuit d m x → Filled d k (push (Growth.inc F n) (T.out F x))

theorem limited {T : Test r n} (h : Uniform T d m) : Limited T d m := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun F _ _ x hx hc => ?_⟩
  obtain ⟨y,hy,he,hs⟩ := hk F x hx hc.1
  exact ⟨_,push_graded (Growth.inc F n) hy,by rw [bd_push,he],(push_cost ..).trans hs⟩

#print axioms combine
#print axioms integral
#print axioms limited

end WeightProof.FieldTest

import TwinField

/-!
Greedy selection of coordinates. At stage j the new vector defeats every correction on the old rows together with j arbitrary filling terms.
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

structure Escapes (d : ℕ) (u : ℕ → Chain G) (D : ℕ → Finset (Slat G)) : Prop where
  old : ∀ i j, i < j → u i ∈ On (D j)
  fresh : ∀ i, ∀ y ∈ On (D i), ¬ Filled d i (u i - y)

theorem steps (u : ℕ → Chain G) {P : ℕ → Prop}
    (h : ∀ k (E : Finset (Slat G)), ∃ i, P i ∧ ∀ y ∈ On E, ¬ Filled d k (u i - y)) :
    ∃ (f : ℕ → ℕ) (D : ℕ → Finset (Slat G)), (∀ i, P (f i)) ∧ Escapes d (u ∘ f) D := by
  choose g hg hn using h
  let D : ℕ → Finset (Slat G) :=
    Nat.rec ∅ (fun i E => E ∪ (u (g i E)).support)
  let f := fun i => g i (D i)
  have he (i) : D (i+1) = D i ∪ (u (f i)).support := rfl
  have hm : Monotone D := monotone_nat_of_le_succ (by
    intro i
    rw [he]
    exact Finset.subset_union_left)
  refine ⟨f,D,fun i => hg i _,?_,fun i => hn i (D i)⟩
  intro i j hij
  apply (Finsupp.mem_supported _ _).mpr
  apply Finset.Subset.trans _ (hm (show i + 1 ≤ j from hij))
  rw [he]
  exact Finset.subset_union_right

theorem shrink {x : Chain G} (h : Filled d k x) (hk : k ≤ m) (t : ℚ) :
    Filled d m (t • x) := by
  obtain ⟨u,hu,he,hk'⟩ := h
  exact ⟨t • u,(Graded _ _).smul_mem _ hu,by rw [map_smul,he],
    (Finset.card_le_card Finsupp.support_smul).trans (hk'.trans hk)⟩

theorem escapes_linear {α : Type} {D : ℕ → Finset (Slat G)} {u : ℕ → Chain G}
    (h : Escapes d u D) {s : Finset α} {g : α → ℕ}
    (he : Set.InjOn g s) (hk : ∀ a ∈ s, k ≤ g a)
    (c : α → ℚ) (hc : Filled d k (∑ a ∈ s, c a • u (g a))) :
    ∀ a ∈ s, c a = 0 := by
  intro a ha
  by_contra hn
  let t := s.filter (fun b => c b ≠ 0)
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image t g ⟨a,Finset.mem_filter.mpr ⟨ha,hn⟩⟩
  obtain ⟨hb',hb''⟩ := Finset.mem_filter.mp hb
  let z := ∑ x ∈ s.erase b, c x • u (g x)
  have hz : z ∈ On (D (g b)) := by
    refine (On _).sum_mem fun x hx => ?_
    obtain ⟨hne,hx'⟩ := Finset.mem_erase.mp hx
    by_cases h0 : c x = 0
    · rw [h0,zero_smul]
      exact zero_mem _
    have hl := hmax x (Finset.mem_filter.mpr ⟨hx',h0⟩)
    have hlt : g x < g b := lt_of_le_of_ne hl fun eq => hne (he hx' hb' eq)
    exact (On _).smul_mem _ (h.old _ _ hlt)
  apply h.fresh (g b) (-(c b)⁻¹ • z) ((On _).smul_mem _ hz)
  have hm := shrink hc (hk b hb') (c b)⁻¹
  rw [← Finset.add_sum_erase _ _ hb',smul_add,inv_smul_smul₀ hb''] at hm
  rw [neg_smul,sub_neg_eq_add]
  exact hm

#print axioms steps
#print axioms shrink
#print axioms escapes_linear

end WeightProof.Spread

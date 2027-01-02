import TwinField

/-!
A family indexed by the subsets of the natural numbers. On each finite subfamily the coordinate labels eventually separate and rise above any prescribed threshold.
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

abbrev Path := Set ℕ

theorem codes : ∃ f : Path → ℕ → ℕ, (∀ a i, i ≤ f a i) ∧
    ∀ s : Finset Path, ∀ᶠ i in 𝓤, Set.InjOn (fun a => f a i) s := by
  obtain ⟨p,hp⟩ := exists_surjective_nat (Finset ℕ)
  let g := Function.surjInv hp
  have hg : Function.Injective g := (Function.rightInverse_surjInv hp).injective
  let f := fun (a : Path) (i : ℕ) => i + g ((Finset.range i).filter (· ∈ a))
  refine ⟨f,fun a i => Nat.le_add_right _ _,?_⟩
  have sep (a b : Path) : ∀ᶠ i in 𝓤, f a i = f b i → a = b := by
    by_cases h : a = b
    · exact Eventually.of_forall fun _ _ => h
    obtain ⟨j,hj⟩ : ∃ j, ¬ (j ∈ a ↔ j ∈ b) := by
      by_contra! h'
      exact h (Set.ext h')
    refine ((eventually_gt_atTop j).filter_mono Nat.hyperfilter_le_atTop).mono ?_
    intro i hi he
    have e := hg (Nat.add_left_cancel he)
    have ee := Finset.ext_iff.mp e j
    simp only [Finset.mem_filter,Finset.mem_range,hi,true_and] at ee
    exact (hj ee).elim
  intro s
  have he : ∀ᶠ i in 𝓤, ∀ a ∈ s, ∀ b ∈ s, f a i = f b i → a = b :=
    (eventually_all_finset s).mpr fun a _ => (eventually_all_finset s).mpr fun b _ => sep a b
  exact he.mono fun _ hi a ha b hb => hi a ha b hb

#print axioms codes

end WeightProof.Spread

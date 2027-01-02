import CoinFractions

/-!
Algebraic averaging over all finite constraints for a lift of translation.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.LinearBar

variable {M N G H : Type} [CommMonoid M] [CommMonoid N] [CommGroup G] [CommGroup H]
    {p q d j : ℕ}


variable {ι : M →* G}

def Fits (ι : M →* G) (S : Finset (G × M)) (a : G → M) : Prop :=
  ∀ t ∈ S, a (ι t.2 * t.1) = t.2 * a t.1

theorem fits_some (h : Fraction ι) (S : Finset (G × M)) : ∃ a : G → M, Fits ι S a := by
  let T := S.image Prod.fst ∪ S.image (fun t => ι t.2 * t.1)
  obtain ⟨b,hb⟩ := finite_cover h T
  have aux (g : G) : ∃ m : M, g ∈ T → ι b * g = ι m := by
    by_cases ht : g ∈ T
    · obtain ⟨m,hm⟩ := hb g ht
      exact ⟨m,fun _ => hm⟩
    exact ⟨1,fun hg => (ht hg).elim⟩
  choose a ha using aux
  let x (t : G × M) := a (ι t.2 * t.1)
  let y (t : G × M) := t.2 * a t.1
  have he (t : G × M) (ht : t ∈ S) : ι (x t) = ι (y t) := by
    have hl := ha _ (Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem Prod.fst ht)))
    have hr := ha _ (Finset.mem_union.mpr
      (.inr (Finset.mem_image_of_mem (fun t => ι t.2 * t.1) ht)))
    change ι (a (ι t.2 * t.1)) = ι (t.2 * a t.1)
    rw [map_mul,← hl,← hr,mul_left_comm]
  obtain ⟨z,hz⟩ := finite_equal h S x y he
  refine ⟨fun g => z * a g,fun t ht => ?_⟩
  exact (hz t ht).trans (mul_left_comm z t.2 _)

def Mean (ι : M →* G) (μ : ((G → M) → ℚ) →ₗ[ℚ] ℚ) : Prop :=
  ∀ (S : Finset (G × M)) f c, (∀ a, Fits ι S a → f a = c) → μ f = c

theorem mean_exists (h : Fraction ι) : ∃ μ, Mean ι μ := by
  let P : Set (((G → M) → ℚ) × ℚ) := {u | ∃ S, ∀ a, Fits ι S a → u.1 a = u.2}
  have both {S T : Finset (G × M)} {a : G → M} (ha : Fits ι (S ∪ T) a) :
      Fits ι S a ∧ Fits ι T a :=
    ⟨fun t ht => ha t (Finset.mem_union_left _ ht),
     fun t ht => ha t (Finset.mem_union_right _ ht)⟩
  have hz : (0 : ((G → M) → ℚ) × ℚ) ∈ P := ⟨∅,fun _ _ => rfl⟩
  have hadd : ∀ u ∈ P, ∀ v ∈ P, u + v ∈ P := by
    rintro u ⟨S,hs⟩ v ⟨T,ht⟩
    exact ⟨S ∪ T,fun a ha => congrArg₂ (· + ·) (hs a (both ha).1) (ht a (both ha).2)⟩
  have graph : ∀ u ∈ P, ∀ v ∈ P, u.1 = v.1 → u.2 = v.2 := by
    rintro u ⟨S,hs⟩ v ⟨T,ht⟩ he
    obtain ⟨a,ha⟩ := fits_some h (S ∪ T)
    exact (hs a (both ha).1).symm.trans ((congrFun he a).trans (ht a (both ha).2))
  obtain ⟨μ,hμ⟩ := graph_extension P ⟨0,hz⟩ hadd graph
  exact ⟨μ,fun S f c hf => hμ (f,c) ⟨S,hf⟩⟩

#print axioms fits_some
#print axioms mean_exists

end WeightProof.LinearBar

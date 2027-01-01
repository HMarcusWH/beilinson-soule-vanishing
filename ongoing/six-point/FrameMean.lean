import FrameDesign

/-!
A linear evaluation at a generic mark exists by algebraic extension.
It imposes neither invariance nor positivity on unbounded functions.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


variable {B : Design G V}

def Evaluates (B : Design G V) (d : ℕ) (μ : (V → ℚ) →ₗ[ℚ] ℚ) :=
  ∀ (L : List V), B.good L → L.length ≤ d → ∀ (f : V → ℚ) (c : ℚ),
    (∀ a, B.good (a::L) → f a = c) → μ f = c

theorem generic_eval (hb : room B d) : ∃ μ, Evaluates B d μ := by
  let ok (S : Finset (List V)) (a : V) :=
    ∀ L ∈ S, B.good L → L.length ≤ d → B.good (a::L)
  have both {S T : Finset (List V)} {a : V} (h : ok (S ∪ T) a) : ok S a ∧ ok T a :=
    ⟨fun L hL => h L (Finset.mem_union.mpr (.inl hL)),
     fun L hL => h L (Finset.mem_union.mpr (.inr hL))⟩
  let P : Set ((V → ℚ) × ℚ) := {u | ∃ S, ∀ a, ok S a → u.1 a = u.2}
  have hz : (0 : (V → ℚ) × ℚ) ∈ P := ⟨∅,fun _ _ => rfl⟩
  have hadd : ∀ u ∈ P, ∀ v ∈ P, u + v ∈ P := by
    rintro u ⟨S,hs⟩ v ⟨T,ht⟩
    refine ⟨S ∪ T,fun a ha => ?_⟩
    exact congrArg₂ (· + ·) (hs a (both ha).1) (ht a (both ha).2)
  have graph : ∀ u ∈ P, ∀ v ∈ P, u.1 = v.1 → u.2 = v.2 := by
    rintro u ⟨S,hs⟩ v ⟨T,ht⟩ he
    obtain ⟨a,ha⟩ := hb (S ∪ T)
    exact (hs a (both ha).1).symm.trans ((congrFun he a).trans (ht a (both ha).2))
  obtain ⟨μ,hμ⟩ := graph_extension P ⟨0,hz⟩ hadd graph
  refine ⟨μ,fun L hL hl f c hc => hμ (f,c) ⟨{L},fun a ha => ?_⟩⟩
  exact hc a (ha L (Finset.mem_singleton_self _) hL hl)

def transported (B : Design G V) (μ : (V → ℚ) →ₗ[ℚ] ℚ) (a : G) : (V → ℚ) →ₗ[ℚ] ℚ where
  toFun f := μ (fun b => f (B.act a b))
  map_add' f g := map_add μ (f ∘ B.act a) (g ∘ B.act a)
  map_smul' c f := map_smul μ c (f ∘ B.act a)

theorem transported_eval {μ : (V → ℚ) →ₗ[ℚ] ℚ} (h : Evaluates B d μ) (a : G) :
    Evaluates B d (transported B μ a) := by
  intro L hL hl f c hc
  refine h (move B a⁻¹ L) (B.transport _ hL _) (by rwa [move_length])
    (fun b => f (B.act a b)) c ?_
  intro b hb
  have he := B.transport _ hb a
  change B.good (B.act a b::move B a (move B a⁻¹ L)) at he
  rw [← move_mul,inv_mul_cancel,move_one] at he
  exact hc _ he

#print axioms generic_eval
#print axioms transported_eval

end WeightProof.Frame

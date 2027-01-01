import TwinField

/-!
Transfer with no support loss for both the original cycle and a proposed filling.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Twin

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

theorem lift_small (f : G →* H) (hf : Function.Surjective f)
    {x : Chain H} (hx : x ∈ Graded _ d) :
    ∃ y ∈ Graded G d, push f y = x ∧ y.support.card ≤ x.support.card := by
  let a := Function.surjInv hf
  refine ⟨N (send a x), N_graded (send_degree a (graded_le hx)),?_,?_⟩
  · rw [← N_push]
    change N (send f (send a x)) = x
    rw [send_send, show (f ∘ a) = id from Function.comp_surjInv hf, send_id, N_eq hx]
  exact (Finset.card_le_card (Finsupp.mapDomain_support (f := Slat.core))).trans
    (Finset.card_image_le.trans ((Finset.card_le_card
      (Finsupp.mapDomain_support (f := Slat.map a))).trans Finset.card_image_le))

theorem transfer (A : ℕ → Type) [∀ i, Field (A i)] (z : Chain (SquareGL (∀ i, A i) n))
    (h : Filled d k (push (QuotientMap A n) z)) :
    ∀ᶠ i in 𝓤, Filled d k (push (Ev A n i) z) := by
  obtain ⟨y,hy,ey,hk⟩ := h
  obtain ⟨w,hw,ew,hs⟩ := lift_small _ (Residue.map_surjective A UF n) hy
  let p := bd w - z
  have he : push (QuotientMap A n) p = 0 := by
    rw [show p = bd w - z by rfl, map_sub, ← bd_push, QuotientMap, ew, ey]
    exact sub_self _
  refine (eventually_push (QuotientMap A n) (Ev A n)
    (Residue.map_eq_iff A UF n) p.support).mono ?_
  intro i hi
  refine ⟨_,push_graded (Ev A n i) hw,?_,(push_cost _ _).trans (hs.trans hk)⟩
  have ee := (hi _ ((Finsupp.mem_supported _ _).mpr (Set.Subset.refl _))).mp he
  rw [show p = bd w - z by rfl, map_sub, ← bd_push, sub_eq_zero] at ee
  exact ee

theorem standard_iff (z : Chain (SquareGL F n)) :
    Filled d k (push (SquareGL.map (std F) n) z) ↔ Filled d k z := by
  constructor
  · intro h
    let x := push (SquareGL.map (constant F) n) z
    have hh : Filled d k (push (QuotientMap (seq F) n) x) := by
      unfold x
      rw [push_push]
      exact h
    obtain ⟨i,hi⟩ := (transfer _ _ hh).exists
    unfold x at hi
    rw [push_push] at hi
    have e : (Ev (seq F) n i).comp (SquareGL.map (constant F) n) = .id _ := by
      apply MonoidHom.ext
      intro g
      apply Units.ext
      ext a b
      rfl
    rwa [e,push_id] at hi
  rintro ⟨v,hv,he,hk⟩
  exact ⟨_,push_graded _ hv,(bd_push _ _).trans (congrArg _ he),(push_cost _ _).trans hk⟩

#print axioms lift_small
#print axioms transfer
#print axioms standard_iff

end WeightProof.Twin

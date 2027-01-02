import RibbonRoute

/-!
A second differential on the normalized monoid bar and its mixed equation.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Ribbon

variable {M N G H : Type} [CommMonoid M] [CommMonoid N] [CommGroup G] [CommGroup H]
    {p q d j : ℕ}

open WeightProof.LinearBar WeightProof.Polar


variable {X : ℕ → Type} [∀ i, CommMonoid (X i)]

def stretch (M : Type) [CommMonoid M] := draw (twice M)

theorem stretch_row (x : Maps M) (hx : x ∈ Row M p) : stretch M x ∈ Row M p :=
  draw_row _ hx

theorem stretch_draw (u : M →* N) (x : Maps N) :
    stretch M (draw u x) = draw u (stretch N x) := by
  ext L
  change x ((L.map (twice M)).map u) = x ((L.map u).map (twice N))
  simp [List.map_map,Function.comp_def,LinearBar.twice]

theorem stretch_cob (x : Maps M) : stretch M (δ M x) = δ M (stretch M x) :=
  (delta_draw _ _).symm

theorem hide (x : Maps M) (hx : x ∈ Row M (p+1)) (h : δ M x = 0) :
    ∃ b ∈ Row M p, δ M b = dodge (stretch M) (p+1) x := by
  obtain ⟨b,hb,hb',he⟩ := scale_bar hx.1 hx.2 h
  have he' : δ M b = stretch M x - (2:ℚ)^(p+1) • x := funext he
  refine ⟨_,(Row M p).smul_mem ((2:ℚ) - 2^(p+1))⁻¹ (show b ∈ Row M p from ⟨hb',hb⟩),?_⟩
  rw [map_smul,he']
  rfl

structure System (X : ℕ → Type) [∀ i, CommMonoid (X i)] where
  up (d : ℕ) : Maps (X d) →ₗ[ℚ] Maps (X (d+1))
  square (d : ℕ) (x : Maps (X d)) : up (d+1) (up d x) = 0
  preserve (d p : ℕ) (x : Maps (X d)) : x ∈ Row (X d) p → up d x ∈ Row (X (d+1)) p
  commute (d : ℕ) (x : Maps (X d)) : δ _ (up d x) = up d (δ _ x)
  equiv (d : ℕ) (x : Maps (X d)) : stretch _ (up d x) = up d (stretch _ x)
  ground (p : ℕ) (x : Maps (X 0)) : x ∈ Row (X 0) (p+1) → x = 0

def MixedZero (Y : System X) := ∀ d p (x : Maps (X (d+1))),
  2 ≤ p → x ∈ Row _ p → Y.up _ x = 0 →
  ∃ b ∈ Row _ p, Y.up d b = isolate (stretch _) 1 (d+1) x

theorem cover_row (Y : System X) (H : MixedZero Y) {x : Maps (X (d+1))}
    (hp : 0 < p) (hx : x ∈ Row _ p) (hc : δ _ (Y.up _ x) = 0) :
    ∃ b ∈ Row _ (p+1), Y.up d b = δ _ (isolate (stretch _) 1 (d+1) x) := by
  rw [Y.commute] at hc
  rw [← isolate_map (δ _) stretch_cob]
  exact H d _ _ (by omega) (delta_row hx) hc

#print axioms stretch_row
#print axioms stretch_draw
#print axioms stretch_cob
#print axioms hide
#print axioms cover_row

end WeightProof.Ribbon

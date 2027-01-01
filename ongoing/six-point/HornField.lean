import HornSpectrum

/-!
A surviving pair has a short word with a transcendental eigenvalue relative to every vanishing field of constants.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Horn

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


open WeightProof.ConfigK

open WeightProof.TraceWords
variable {a b : ListAt F n (d+1)} {u : Fin (d+2) → Single F n}

theorem finite_choice (a b : ListAt F n (d+1)) :
    {u : Fin (d+2) → Single F n | ∀ i, Carries a b i (u i)}.Finite := by
  let j (i : Fin (d+2)) := i.succAbove (0 : Fin (d+1))
  let C (i : Fin (d+2)) : Set (Single F n) :=
    Set.range fun p : signs F n => (a (j i))⁻¹ * p.val * b (j i)
  have hc : ∀ i, (C i).Finite := fun _ => Set.finite_range _
  refine (Set.Finite.pi hc).subset ?_
  intro v hv i _
  obtain ⟨p,hp,he⟩ := away (hv i) (Fin.succAbove_ne i 0)
  refine ⟨⟨p,hp⟩,?_⟩
  change (a (j i))⁻¹ * p * b (j i) = v i
  rw [mul_assoc,← he,inv_mul_cancel_left]

theorem root_survivor {K : Type} [Field K] [IsAlgClosed K] [Algebra K F] [IsAlgClosed F]
    (ha : Vanishes K q (d+1)) (h : ∀ i, Carries a b i (u i)) (hf : Fails q ⟨n,a,b⟩) :
    ∃ t ∈ ball (Set.range (moveAt u)) (2*(n*n)-1),
      ∃ y ∈ t.val.val.charpoly.roots, ¬ IsIntegral K y := by
  obtain ⟨x,hx⟩ := Copies.primitive_survivor (tracks_normalized h) hf
  by_contra! hh
  exact hx (Coefficients.vanishes (limited_over (f := (normalized u).subtype) (k := K)
    (Set.finite_range _) (generation u) hh) (by omega) ha x.val)

theorem field_growth [Infinite F] {K : Type} [Field K] [IsAlgClosed K] [Algebra K F]
    (ha : Vanishes K q (d+1)) (h : ∀ i, Carries a b i (u i)) (hf : Fails q ⟨n,a,b⟩)
    (hn : 0 < n) (l : ℕ) :
    l+1 ≤ Module.finrank K (space K (normalized u).subtype (Set.range (moveAt u)) l) := by
  obtain ⟨x,hx⟩ := Copies.primitive_survivor (tracks_normalized h) hf
  exact unbounded_growth hn (Set.finite_range _) (generation u)
    (fun hb => hx (Coefficients.vanishes hb (by omega) ha x.val)) _

#print axioms finite_choice
#print axioms root_survivor
#print axioms field_growth

end WeightProof.Horn

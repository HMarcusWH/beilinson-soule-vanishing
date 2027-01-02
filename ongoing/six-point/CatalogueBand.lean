import CatalogueCompose

/-!
Every surviving slot costs one degree and at least one exponent under doubling.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Catalogue

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}


variable {T : V →ₗ[ℚ] V} {A : Family F T d}

theorem law_step (ih : Law F V (j+1)) : Law F V (j+1+1) := by
  intro T d A hd G inst L hl x
  cases L with
  | nil => simp at hl
  | cons a L =>
    have hL : L.length = j+1 := Nat.succ.inj hl
    have hu : ∀ p q (e : p+q=d), 0 < p → 0 < q → ∀ u : Space F p, ∀ v : Hom G q,
        slice A e L u v ∈ band T (j+1+1) d := by
      intro p q e hp hq u v
      suffices hh : band (double F p) 1 p ≤ (band T (j+1+1) d).comap ((slice A e L).flip v)
        from hh (spectrum F hp u)
      exact band_le fun i hi hiq y hy =>
        reduced_band_le T hi hiq e (ih _ _ (strip A e y i hy) hq G L hL v)
    cases L with
    | nil => simp at hL
    | cons b L => exact two_slots A hd a b L _ x hu

theorem spectrum_run (A : Family F T d) (hd : 0 < d) (L : List (Port F G))
    (hL : 0 < L.length) (x : Hom G d) :
    A.run L x ∈ band T L.length d := by
  have hh (n : ℕ) : Law F V (n+1) := by
    induction n with
    | zero => exact law_one F V
    | succ n ih => exact law_step ih
  have ht := hh (L.length-1)
  rw [Nat.sub_add_cancel hL] at ht
  exact ht _ d A hd _ L rfl x

theorem mixed_zero (A : Family F T d) (hd : 0 < d) (L : List (Port F G))
    (hL : 2 ≤ L.length) (x : Hom G d) :
    isolate T 1 d (A.run L x) = 0 :=
  isolate_band hL (spectrum_run A hd L (by omega) x)

#print axioms law_step
#print axioms spectrum_run
#print axioms mixed_zero

end WeightProof.Catalogue

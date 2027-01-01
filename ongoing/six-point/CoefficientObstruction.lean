import CoefficientCover

/-!
Every surviving class requires unbounded coefficient dimension at every finite index. Quantitative exclusions for covers.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Coefficients

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]


open WeightProof.Grid Stable WeightProof.Integral

variable {q l : ℕ}


open PolyRep WeightProof.Constants
open scoped Pointwise

variable [Algebra k F] {f : G →* Single F n} {g : G →* Single F m}


open WeightProof.Horn WeightProof.Twin

def Small (f : G →* Single F n) : Prop :=
  ∀ (k : Type) [Field k] [Algebra k F], Limited k f

variable {H : Type} [Group H] {φ : H →* G}

theorem obstruction [IsAlgClosed F] (ha : Vanishes Qbar q (d+1))
    (h : Small f) (x : Hom G (d+1)) : detect q f x = 0 := by
  obtain ⟨p,hc⟩ := CharP.exists F
  have : CharP F p := hc
  rcases CharP.char_is_prime_or_zero F p with hl | rfl
  · have : Fact p.Prime := ⟨hl⟩
    let _ := (ZMod.castHom (dvd_refl p) F).toAlgebra
    let _ := (IsAlgClosed.lift : Pbar p →ₐ[ZMod p] F).toRingHom.toAlgebra
    exact vanishes (h (Pbar p)) (by omega)
      (Bounded.algebraic (ZMod p) _ _ _ (by omega)) x
  · have : CharZero F := CharP.charP_to_charZero F
    let _ := (IsAlgClosed.lift : Qbar →ₐ[ℚ] F).toRingHom.toAlgebra
    exact vanishes (h Qbar) (by omega) ha x

theorem impossible_index [IsAlgClosed F] (ha : Vanishes Qbar q (d+1))
    (x : Hom G (d+1)) (h : detect q f x ≠ 0) (φ : H →* G) [φ.range.FiniteIndex] :
    ¬ Small (f.comp φ) := fun hs =>
  h (obstruction ha (fun k _ _ => finite_index (hs k)) x)

theorem index_bounds [IsAlgClosed F] (ha : Vanishes Qbar q (d+1))
    (x : Hom G (d+1)) (h : detect q f x ≠ 0) (hu : Cofactor.Faces G (d+1))
    (hc : Fibre.Cover φ) (hm : 0 < m) (hb : Built H F (m+1) (f.comp φ)) :
    d+1 < m + Nat.card (G ⧸ φ.range) ∧
      (φ.range.Normal → 2^(d+1-m) ≤ Nat.card (G ⧸ φ.range)) := by
  have he : ¬ Cofactor.Budget φ.range (d+1) m := by
    intro ht
    exact h (obstruction ha (fun k _ _ => from_cover k hu hc hm ht hb) x)
  exact ⟨lt_of_not_ge (fun hp => he (.inl hp)),
    fun hn => le_of_not_gt (fun hp => he (.inr ⟨hn,hp⟩))⟩

#print axioms obstruction
#print axioms impossible_index
#print axioms index_bounds

end WeightProof.Coefficients

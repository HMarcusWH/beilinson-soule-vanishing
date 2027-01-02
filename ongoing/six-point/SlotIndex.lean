import SlotSpectrum
import PassProduct

/-!
Every functional on the kernel is read on primitive inputs by a functional one degree higher.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Socket

variable {R : Type} [Ring R]

open WeightProof.Pass

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]


open WeightProof.Grid WeightProof.Polar

theorem index_form {d : ℕ} (hd : 0 < d) (l : Hom (collapse F V).ker d →ₗ[ℚ] ℚ) :
    ∃ B : Hom (Out F V) (d+1) →ₗ[ℚ] ℚ,
      ∀ {H J : Type} [Group H] [Group J] {φ : J × H →* Out F V}
        {a : J} {i : H →* (collapse F V).ker},
        Trace (collapse F V) φ a i → a ≠ 1 → ∀ x : Prim H d,
        B (fwd (d+1) φ (cross (show 1+d=d+1 by omega) (loop a) x.val)) =
          l (fwd d i x.val) := by
  let D := copies F V
  let T := fwd d D.fibre
  let f := l.comp (isolate T 1 d)
  have he : LinearOnCopies D f := by
    intro x
    have hs := isolate_image (D.fibreLaw d hd x) 1
    rw [pow_one] at hs
    change l (isolate T 1 d (T x)) = _ • l (isolate T 1 d x)
    rw [isolate_map (S := T) T (fun _ => rfl),hs,map_smul]
  obtain ⟨v,w,hw⟩ := residue_exists onto quiet_collapse he
  refine ⟨-bill (co_res hw),?_⟩
  intro H J _ _ φ a i ht ha x
  rw [LinearMap.neg_apply,read onto hw ht ha hd,neg_neg]
  have hx : T (fwd d i x.val) = (2 : ℚ)^1 • fwd d i x.val := by
    rw [pow_one]
    exact adds_prim (double_adds rail_small) (pfwd d i x)
  exact congrArg l (isolate_fixed hx d)

#print axioms index_form

end WeightProof.Socket

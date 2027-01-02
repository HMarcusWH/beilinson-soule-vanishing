import CoefficientBuild

/-!
Descent without a rank restriction on the detected representation.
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


theorem right {f : G →* Single F (n+m)} (h : Preserves f)
    (hf : Limited k f) : Limited k (rightBlock h).toHomUnits := by
  obtain ⟨A,hA,hf⟩ := hf
  exact ⟨A,hA,fun t i j => hf t (i.natAdd n) (j.natAdd n)⟩

theorem flip {g : G →* Single F n} (b : Single F n)
    (he : ∀ t, b * f t = g t * b) (h : Limited k f) : Limited k g := by
  refine conjugate b⁻¹ (fun t => ?_) h
  apply mul_left_cancel (a := b)
  rw [← mul_assoc,mul_inv_cancel,one_mul,← mul_assoc,he,mul_inv_cancel_right]

variable [IsAlgClosed k]

theorem descend (hf : Limited k f) : Descends k f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact no_axes k f
    obtain ⟨m,t,rfl,hp,g,b,he,hg,r,hr⟩ := peel k (by omega) (to_model hf)
    obtain ⟨s,hs⟩ := ih t (by omega) (right hg (flip b he hf))
    refine ⟨join r s,fun l hl x => ?_⟩
    rw [map_join,symbol_join hl,peel_symbols b he hg hl,hr,hs l hl]

theorem vanishes (h : Limited k f) (hd : 0 < d) (hk : Vanishes k q d)
    (x : Hom G d) : detect q f x = 0 := by
  obtain ⟨r,hr⟩ := descend h
  rw [detect_apply,hr d hd]
  exact scalar_zero (algebraMap k F) hd hk r x

#print axioms right
#print axioms flip
#print axioms descend
#print axioms vanishes

end WeightProof.Coefficients

import PaintDual
import OneSource

/-!
A single configuration cocycle has to satisfy simultaneous representation identities on every source cycle. The auxiliary functions on representations can be chosen separately on each cycle.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open Matrix Module WeightProof.Polar

variable {F : Type} [Field F] {m : ℕ}


open WeightProof.Grid WeightProof.Integral
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate

open WeightProof.OneCycle

variable {B : Design G V} {H : Type} [Group H] {L : List V} {w : ℕ}

open PolyRep Stable

abbrev Values (G F : Type) [Group G] [Field F] :=
  ∀ k : ℕ, (G →* Single F k) → ℚ

structure Rules (n w : ℕ) (D : Values G F) : Prop where
  smaller : ∀ k, k < n → ∀ g, D k g = 0
  equiv : ∀ {i} (f g : G →* Single F i) (u : Single F i),
    (∀ a, u * f a = g a * u) → D i f = D i g
  block : ∀ {i j} {f : G →* Single F (i+j)} (h : Polar.Preserves (n := i) (m := j) f),
    D _ f = D i (leftBlock h).toHomUnits + D j (rightBlock h).toHomUnits
  product : ∀ {i j} (f : G →* Single F i) (g : G →* Single F j),
    D _ (tens f g) = (i:ℚ) * D j g + (j:ℚ) * D i f
  square : ∀ {i} (f : G →* Single F i), D _ (exterior f) =
    ((i:ℚ) - (2:ℚ)^w / 2) * D i f
  scale : ∀ {i} (χ : G →* Fˣ) (f : G →* Single F i), D _ (twist χ f) = D i f
  characters : ∀ {i} (f : G →* Single F i), ∃ E : PolyRep.Fun i →ₗ[ℚ] ℚ,
    ∀ k (ρ : PolyRep i k), E ρ.char = D k ((ρ.gl F).comp f)
  vanishing : ∀ f, ¬ Independent f → D n f = 0

def numbers (ℓ : Weight F d w →ₗ[ℚ] ℚ) (x : Hom G d) : Values G F :=
  fun _ f => ℓ (detect w f x)

theorem number_rules (hd : 0 < d) (hw : 1 < w) (hs : NoSplit F d w)
    (hm : First F d w n) (ℓ : Weight F d w →ₗ[ℚ] ℚ) (x : Hom G d) :
    Rules n w (numbers ℓ x) := by
  constructor
  · intro k hk g
    have hh : detect w g x = 0 := Classical.byContradiction fun ht => hm _ hk (seen_rep ht)
    rw [numbers,hh,map_zero]
  · intro i f g u h
    rw [numbers,numbers,detect_conj u h]
  · intro i j f h
    rw [numbers,detect_blocks hd _ h,map_add]
    rfl
  · intro i j f g
    rw [numbers,detect_tens hd hs,map_add,map_smul,map_smul]
    rfl
  · intro i f
    rw [numbers,detect_wedge hd hs,map_smul]
    rfl
  · intro i χ f
    rw [numbers,detect_twist hd hw hs]
    rfl
  · intro i f
    obtain ⟨E,he⟩ := evaluator hd (fwd d f x)
    refine ⟨ℓ.comp ((pick F d w).comp E),fun k ρ => ?_⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,he _,symbol_comp]
    rfl
  intro f h
  have hh : detect w f x = 0 := Classical.byContradiction fun ht =>
    h (first_independent hd hs hm ht)
  rw [numbers,hh,map_zero]

def Predicts (B : Design G V) (x : Cycle H d) (f : H →* G) (t : List V → ℚ) (a : ℚ) :=
  ∀ S, Within S (push f x.val) → ∀ (A : List V) (b : V), A.length = d →
    Ready B S (A ++ [b]) → evaluate B b A t (push f x.val) = a

def Compatible (F : Type) [Field F] (n d w : ℕ) (t : List (Vec F n) → ℚ) :=
  ∀ (H : Type) [Group H] (x : Cycle H d), ∃ D : Values H F, Rules n w D ∧
    ∀ f, Predicts (arbitraryRows F n) x f t (D n f)

theorem predicts_detect {t : List (Vec F n) → ℚ} {ℓ : Weight F d w →ₗ[ℚ] ℚ}
    (ht : Accounts (arbitraryRows F n) d t (ℓ.comp (detect w (MonoidHom.id _))))
    (x : Cycle H d) (f : H →* Single F n) :
    Predicts (arbitraryRows F n) x f t (ℓ (detect w f (cl d x))) := by
  intro S hw A b hp ha
  have he := ht (pushCycle d f x) S hw A b hp ha
  rwa [LinearMap.comp_apply,← fwd_cl,detect_comp,MonoidHom.id_comp] at he

theorem compatible_detect (hd : 0 < d) (hw : 1 < w) (hs : NoSplit F d w)
    (hm : First F d w n) {t : List (Vec F n) → ℚ} {ℓ : Weight F d w →ₗ[ℚ] ℚ}
    (ht : Accounts (arbitraryRows F n) d t (ℓ.comp (detect w (MonoidHom.id _)))) :
    Compatible F n d w t :=
  fun _ _ x => ⟨_,number_rules hd hw hs hm ℓ (cl d x),predicts_detect ht x⟩

#print axioms number_rules
#print axioms predicts_detect
#print axioms compatible_detect

end WeightProof.Frame

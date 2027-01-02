import PolarTwist
import PolarRoot

/-!
Minimum detecting rank can be attained with determinant one. Lifting
through a finite central kernel handles all field characteristics.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Polar

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


open Matrix WeightProof.Fibre

variable {w k : ℕ} {S : Submodule ℚ (Weight F d w)} {x : Hom G d}

def inverseDet (f : G →* Single F n) : G →* Fˣ :=
  (GeneralLinearGroup.det.comp f)⁻¹

def normalized (f : G →* Single F n) : rootGroup (inverseDet f) n →* Single F n :=
  twist (rootMap (inverseDet f) n) (f.comp (baseMap (inverseDet f) n))

theorem normalized_special (f : G →* Single F n) : Special (normalized f) := by
  intro u
  rw [normalized,twist_det,root_pow]
  exact inv_mul_cancel _

theorem normalized_detect (hd : 0 < d) (hw : 1 < w) (hs : NoSplit F d w)
    (f : G →* Single F n) (y : Hom (rootGroup (inverseDet f) n) d) :
    detect w (normalized f) y = detect w f (fwd d (baseMap (inverseDet f) n) y) := by
  rw [normalized,detect_twist hd hw hs,detect_comp]

theorem special_lift [IsAlgClosed F] (hd : 0 < d) (hw : 1 < w) (hs : NoSplit F d w)
    (hn : 0 < n) (f : G →* Single F n) (x : Hom G d) :
    ∃ (H : Type) (_ : Group H) (φ : H →* G), Cover φ ∧
      ∃ (y : Hom H d) (g : H →* Single F n), fwd d φ y = x ∧ Special g ∧
        detect w g y = detect w f x := by
  have hc := base_cover (inverseDet f) hn
  obtain ⟨y,hy⟩ := cover_surj hc d x
  exact ⟨_,_,_,hc,y,normalized f,hy,normalized_special f,
    by rw [normalized_detect hd hw hs,hy]⟩

theorem minimal_special [IsAlgClosed F] (hd : 0 < d) (hw : 1 < w) (hs : NoSplit F d w)
    {f : G →* Single F n} (hn : detect w f x ∉ S) :
    ∃ k, w ≤ k ∧ k ≤ n ∧ (∀ l, l < k → ¬ Possible S x l) ∧
    ∃ (H : Type) (_ : Group H) (φ : H →* G), Cover φ ∧
      ∃ (y : Hom H d) (g : H →* Single F k),
        fwd d φ y = x ∧ Special g ∧ Independent g ∧ detect w g y ∉ S := by
  obtain ⟨k,hk,hkn,hm,U,inst,φ,hc,y,g,he,_,hg⟩ := minimal_lift hd hs hn
  obtain ⟨V,inst',τ,ht,z,t,hz,hs',ht'⟩ := special_lift hd hw hs (by omega) g y
  have hh : fwd d (φ.comp τ) z = x := by rw [← fwd_fwd,hz,he]
  have hh' : detect w t z ∉ S := ht'.symm ▸ hg
  exact ⟨k,hk,hkn,hm,V,inst',_,compose hc ht,z,t,hh,hs',
    minimal_independent hd hs hm (compose hc ht) hh hh',hh'⟩

#print axioms normalized_special
#print axioms normalized_detect
#print axioms special_lift
#print axioms minimal_special

end WeightProof.Polar

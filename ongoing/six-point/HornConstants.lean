import ConstantTest
import HornFiniteRank
import TwinUniversal

/-!
A surviving symbol in small rank must already occur over the algebraic closure of the prime field.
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

open WeightProof.Twin

variable [IsAlgClosed F] {a b : ListAt F n (d+1)}

theorem small_detect_zero (h : Cofactor.Faces G (d+1))
    (hf : Vanishes Qbar q (d+1)) (f : G →* Single F m) (hm : m < d+1)
    (x : Hom G (d+1)) : detect q f x = 0 := by
  obtain ⟨p,hc⟩ := CharP.exists F
  have : CharP F p := hc
  rcases CharP.char_is_prime_or_zero F p with hl | rfl
  · have : Fact p.Prime := ⟨hl⟩
    let _ := (ZMod.castHom (dvd_refl p) F).toAlgebra
    let _ := (IsAlgClosed.lift : Pbar p →ₐ[ZMod p] F).toRingHom.toAlgebra
    exact Constants.constant_detect (Pbar p) h f hm (by omega)
      (Bounded.algebraic (ZMod p) _ _ _ (by omega)) x
  · have : CharZero F := CharP.charP_to_charZero F
    let _ := (IsAlgClosed.lift : Qbar →ₐ[ℚ] F).toRingHom.toAlgebra
    exact Constants.constant_detect Qbar h f hm (by omega) hf x

theorem tracks_large {U : Subgroup (Single F n)} (h : Tracks U a b)
    (hu : Cofactor.Faces U (d+1)) (ha : Vanishes Qbar q (d+1))
    (hb : Fails q ⟨n,a,b⟩) : d+1 ≤ n := by
  by_contra! hn
  obtain ⟨z,hz,he,_⟩ := tracks_detect h hb
  exact he ((test_push U.subtype hz).mpr (small_detect_zero hu ha U.subtype hn (cl _ ⟨z,hz⟩)))

theorem constant_cutoff (ha : Vanishes Qbar q (d+1)) (h : Paired a b)
    (hb : Fails q ⟨n,a,b⟩) : d+1 ≤ n := by
  choose u hu using h
  have hw : ∀ i, Carries a b i (u i) := hu
  exact tracks_large (tracks_normalized hw) (normalized_faces hw) ha hb

#print axioms small_detect_zero
#print axioms tracks_large
#print axioms constant_cutoff

end WeightProof.Horn

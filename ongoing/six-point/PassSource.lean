import PassClimb
import PassSeed

/-!
Eigenfunctionals with eigenvalue two are preserved throughout the descent.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pass

variable {G P H J : Type} [Group G] [Group P] [Group H] [Group J]
    {π : G →* P} {d p q : ℕ}


variable {h g u c : Box G P} {b : Box P P}


variable {D : Copies π} {i j n : ℕ} {A : Set (Box G P)}

variable {ℓ : Hom π.ker d →ₗ[ℚ] ℚ}

def LinearOnCopies (D : Copies π) (ℓ : Hom π.ker d →ₗ[ℚ] ℚ) :=
  ∀ x, ℓ (fwd d D.fibre x) = (2:ℚ) • ℓ x

theorem carries_trim (hl : LinearOnCopies D ℓ) (hu : Carries π d ℓ u) (hi : 2 ≤ i) :
    Carries π d ℓ (trim D i u) := by
  refine ⟨trim_equiv D _ hu.equiv,?_,?_⟩
  · intro y hy x hx
    rw [trim_apply,← raw_push,hu.closed _ hy _ hx,
      hu.closed (push D.down y) (send_degree _ hy) (push D.up x) (send_degree _ hx),
      smul_zero,sub_zero,smul_zero]
  intro x
  have he : push D.up (push π.ker.subtype x.val) =
      push π.ker.subtype (push D.fibre x.val) := by
    rw [push_push,push_push]
    exact congrArg (fun f => push f x.val) (MonoidHom.ext D.restrict)
  have hn := Polar.power_ne (show 1 ≠ i by omega)
  rw [pow_one] at hn
  rw [trim_apply,push_one,map,map_one,hu.value,he]
  change ((2:ℚ) - 2^i)⁻¹ • (u _ (push π.ker.subtype (pushCycle d D.fibre x).val) -
    (2:ℚ)^i • ℓ (cl d x)) = _
  rw [hu.value,← fwd_cl,hl _,← sub_smul,inv_smul_smul₀ hn]

theorem seed_prepared (hs : Function.Surjective π) (hl : LinearOnCopies D ℓ) :
    Prepared π D 1 d (Seed π d ℓ) := by
  refine ⟨start_seed hs _,?_,?_,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact hco hu.equiv
  · rintro _ ⟨u,hu,rfl⟩ y _ x _
    rw [LinearMap.comp_apply,raw_raw,map_zero,LinearMap.zero_apply]
  · rintro _ ⟨u,hu,rfl⟩ y hy
    exact hu.closed _ (raw_degree hy)
  rintro _ ⟨u,hu,rfl⟩ i hi
  exact ⟨_,carries_trim hl hu hi,(trim_face ..).symm⟩

theorem seed_solved (hs : Function.Surjective π) (hq : Quiet π) (hl : LinearOnCopies D ℓ) :
    ∃ u, Carries π d ℓ u ∧ Solved π 1 d (u.comp raw) := by
  have hi : ∃ h ∈ Seed π d ℓ, Integrable π 1 d h := by
    obtain ⟨h,hh⟩ := start_seed hs ℓ
    exact ⟨h,hh,seed_integrable hs hq hh⟩
  obtain ⟨_,⟨u,hu,rfl⟩,hh⟩ := solve hs hq (seed_prepared hs hl) (fun _ => hi)
  exact ⟨u,hu,hh⟩

#print axioms carries_trim
#print axioms seed_prepared
#print axioms seed_solved

end WeightProof.Pass

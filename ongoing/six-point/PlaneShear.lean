import PlaneRelative
import FrameAction

/-!
Internal shear erasure for subgroups closed under block projection and containing the dilation whenever it exists.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open WeightProof.Shear

variable {R : Type} [Ring R] {e : R} {K D : Subgroup Rˣ}

theorem internal_retract (h : Preserves e K.subtype) (hle : D ≤ K)
    (hd : ∀ a : K, eraseRep h a ∈ D)
    (hc : ∀ b ∈ D, e*b.val = b.val*e) : Retracts D K := by
  refine ⟨hle,(eraseRep h).codRestrict D hd,?_⟩
  intro b hb
  apply Units.ext
  change (eraseRep h b).val = b.val.val
  rw [erase_val]
  change b.val.val - (e*b.val.val - b.val.val*e) = b.val.val
  rw [hc _ hb,sub_self,sub_zero]

variable (F : Type) [Field F] [Algebra F R]

include F in
theorem internal_carries (h : Preserves e K.subtype) (he : e*e = e) (hle : D ≤ K)
    (hd : ∀ a : K, eraseRep h a ∈ D) (hm : ∀ b : Rˣ, b.val = 1+e → b ∈ K) (q : ℕ) :
    Carries K D q := by
  let c : K →* K := (eraseRep h).codRestrict K fun a => hle (hd a)
  refine carries_end hle c hd ?_
  have hn : Normalizes c (offGroup K e) := fun a b hb => erase_normalizes h a b.val hb
  have ht : ∀ a, (c a)⁻¹ * MonoidHom.id K a ∈ offGroup K e := fun a => erase_diff h a
  have hi : fwd q (MonoidHom.id K) = LinearMap.id := LinearMap.ext fwd_id
  rw [← hi]
  by_cases h2 : (2 : F) = 0
  · exact shear_fwd (off_comm K e) hn ht 1
      (by intro a;simp) (.inr (fun a =>
        Subtype.ext (Subtype.ext (congrArg (fun z : shear e => z.val) (twice_off F h2 (unwrap a)))))) q
  obtain ⟨b,hb⟩ := doubles F he h2
  let u : K := ⟨b,hm b hb⟩
  exact shear_fwd (off_comm K e) hn ht u⁻¹
    (fun a => Subtype.ext (doubles_central hb h a))
    (.inl (fun a => Subtype.ext (doubles_action hb (unwrap a)))) q

#print axioms internal_retract
#print axioms internal_carries

end WeightProof.Frame

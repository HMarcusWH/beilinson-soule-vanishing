import PoleCoordinates

/-!
On a common finite subspace the prescribed action is exactly stabilization by identity.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pole

open WeightProof.Socket WeightProof.Pass
variable {F : Type} [Field F]


open PolyRep Stable
open Matrix WeightProof.Integral WeightProof.Polar

variable {m : ℕ}


variable {G B : Type} [Group G] [AddCommGroup B] [Module F B] {k d : ℕ}

open WeightProof.OneCycle

theorem convert_pad_left (g : Single F m) (x : Fin (m+k) → F) :
    firstPart k ((convertGL F (m+k) (SquareGL.pad F (Nat.le_add_right m k) g)).val x) =
      (convertGL F m g).val (firstPart k x) := by
  funext i
  rw [firstPart,convert_apply,Fin.sum_univ_add,convert_apply,SquareGL.pad_add]
  simp [-Fin.natAdd_eq_addNat,SquareGL.block_val,Mat.block_LL,Mat.block_LR,firstPart]

theorem convert_pad_right (g : Single F m) (x : Fin (m+k) → F) :
    lastPart m ((convertGL F (m+k) (SquareGL.pad F (Nat.le_add_right m k) g)).val x) =
      lastPart m x := by
  funext i
  rw [lastPart,convert_apply,Fin.sum_univ_add,SquareGL.pad_add]
  simp [-Fin.natAdd_eq_addNat,SquareGL.block_val,Mat.block_RL,Mat.block_RR,lastPart,one_apply]

theorem united_action {s : Port F (Fin m → F) B} {v : (Fin k → F) →ₗ[F] B}
    (hv : ∀ a, s.leave (v a) = 0) (g : Single F m) (x : Fin (m+k) → F) :
    putAt s (convertGL F m g).val (united s v x) =
      united s v ((convertGL F (m+k) (SquareGL.pad F (Nat.le_add_right m k) g)).val x) := by
  rw [putAt_apply,first_ret hv]
  simp only [united,LinearMap.coe_mk,AddHom.coe_mk,convert_pad_left,convert_pad_right,map_sub]
  abel

theorem finite_compression {u : G →* (Module.End F B)ˣ} (hu : ∀ g, Tiny ((u g).val-1))
    (p : Single F m →* G) (s : Port F (Fin m → F) B)
    (hp : ∀ g, (u (p g)).val = putAt s (convertGL F m g).val)
    (S : Finset G) :
    ∃ (k : ℕ) (H : Subgroup G) (_ : ∀ g ∈ S, g ∈ H) (q : Single F m →* H)
      (w : H →* Single F (m+k)),
      H.subtype.comp q = p ∧ w.comp q = SquareGL.pad F (Nat.le_add_right m k) := by
  obtain ⟨V,hV,he,hS⟩ := finite_envelope s.enter S (fun g => (u g).val-1) hu
  obtain ⟨k,v,t,hv,ht,hVt⟩ := coordinates s V hV he
  let H := within u t.enter.range
  have hh (g : Single F m) : p g ∈ H := by
    change ((u (p g)).val-1).range ≤ t.enter.range
    rw [hp,putAt,add_sub_cancel_left]
    exact (LinearMap.range_comp_le_range _ _).trans (he.trans hVt)
  let q := p.codRestrict H hh
  refine ⟨k,H,(fun g hg => (hS g hg).trans hVt),q,shorten u t,rfl,?_⟩
  apply MonoidHom.ext
  intro g
  apply convert_inj
  apply Units.ext
  rw [MonoidHom.comp_apply,shorten_apply]
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  change t.leave ((u (p g)).val (t.enter x)) = _
  rw [hp,ht,united_action hv,← ht,t.back]

#print axioms convert_pad_left
#print axioms convert_pad_right
#print axioms united_action
#print axioms finite_compression

end WeightProof.Pole

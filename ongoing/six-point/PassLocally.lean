import PassBand
import OneSource

/-!
A doubling from two commuting copies. Conjugacy is needed only on finite sets.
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


open WeightProof.Grid WeightProof.Polar WeightProof.OneCycle

def Locally (r s : H →* G) := ∀ S : Finset H, ∃ t : G, ∀ b ∈ S, t * r b = s b * t

theorem locally_fwd {r s : H →* G} (h : Locally r s) (d : ℕ) : fwd d r = fwd d s := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y,rfl⟩ := cl_surj d x
  obtain ⟨z,hz⟩ := restrict_cycle y.prop
  let K := generated y.val
  have ht : fwd d K.subtype (cl d z) = cl d y := by
    rw [fwd_cl]; exact congrArg (cl d) (Subtype.ext hz)
  obtain ⟨t,he⟩ := h (labels y.val)
  have hc : fwd d (r.comp K.subtype) = fwd d (s.comp K.subtype) := by
    refine fwd_conj _ _ t (fun a => ?_)
    let L : Subgroup H :=
      { carrier := {u | t * r u = s u * t}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          change t * r a = s a * t at ha
          change t * r b = s b * t at hb
          change t * r (a*b) = s (a*b) * t
          rw [map_mul,map_mul,← mul_assoc,ha,mul_assoc, hb,mul_assoc]
        inv_mem' := by
          intro a ha
          change t * r a = s a * t at ha
          change t * r a⁻¹ = s a⁻¹ * t
          rw [map_inv,map_inv,eq_inv_mul_iff_mul_eq,← mul_assoc,← ha,mul_inv_cancel_right] }
    have hs : K ≤ L := sInf_le (s := {K : Subgroup H | (labels y.val : Set H) ⊆ K})
      (show (labels y.val : Set H) ⊆ L from fun a ha => he a ha)
    exact hs a.prop
  rw [← ht,fwd_fwd,fwd_fwd,hc]

structure Adds (a : H × H →* H) : Prop where
  left : Locally (a.comp (MonoidHom.inl H H)) (MonoidHom.id H)
  right : Locally (a.comp (MonoidHom.inr H H)) (MonoidHom.id H)
  middle : Locally ((a.comp (diag H)).comp a) (a.comp ((a.comp (diag H)).prodMap (a.comp (diag H))))

theorem adds_prim {a : H × H →* H} (ha : Adds a) (x : Prim H d) :
    fwd d (a.comp (diag H)) x.val = (2 : ℚ) • x.val := by
  have he := congrArg Subtype.val (pfwd_pair a x)
  rw [Submodule.coe_add,coe_pfwd,coe_pfwd,coe_pfwd,locally_fwd ha.left,locally_fwd ha.right,
    fwd_id,← two_smul ℚ] at he
  exact he

theorem adds_spectrum {a : H × H →* H} (ha : Adds a) : Spectrum (a.comp (diag H)) := by
  let D := a.comp (diag H)
  intro d hd
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro x
    apply band_lift hd
    let W := (band (fwd d D) 2 d).comap (fwd d a)
    have hW (p q : ℕ) (e : p+q=d) (hp : 0 < p) (hq : 0 < q)
        (u : Hom H p) (v : Hom H q) : cross e u v ∈ W := by
      subst d
      have hh (y : Hom (H × H) (p+q)) :
          fwd (p+q) D (fwd (p+q) a y) = fwd (p+q) a (fwd (p+q) (D.prodMap D) y) := by
        rw [fwd_fwd,fwd_fwd,locally_fwd ha.middle]
      refine band_map (fwd (p+q) a) hh ?_
      exact band_mul (l := 1) (k := 1) (T := fwd p D) (S := fwd q D)
        (cross rfl) (cross_fwd rfl D D) (ih p (by omega) hp u) (ih q (by omega) hq v)
    have hm := Submodule.mem_comap.mp (mixed_span (.id H) (.id H) hd W hW x)
    change fwd d a (fwd d (diag H) x - fwd d (MonoidHom.inl H H) x -
      fwd d (MonoidHom.inr H H) x) ∈ _ at hm
    rw [map_sub,map_sub,fwd_fwd,fwd_fwd,fwd_fwd,locally_fwd ha.left,locally_fwd ha.right,
      fwd_id,sub_sub,← two_smul ℚ] at hm
    exact hm

#print axioms locally_fwd
#print axioms adds_prim
#print axioms adds_spectrum

end WeightProof.Pass

import PlaneRelative
import RayPair

/-!
Adjust the first primitive to be invariant under an involution only on cycles relative to a retract. This does not require the entire point stabilizer to be preserved.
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

variable {B : Design G V} {h g : Row G V} {L : List V} {f : Form G}
  {K U : Subgroup G} {x : Chain G} {a b : V} {u : G}

variable {D T : Subgroup G} {τ : G →* G} {c : V}


variable {φ : G →* G} {r : Form G}
def StableUnder (K : Subgroup G) (τ : G →* G) := ∀ a ∈ K, τ a ∈ K

def Respects (K : Subgroup G) (d : ℕ) (τ : G →* G) (f : Form G) :=
  ∀ x ∈ Degree G d, raw x ∈ rel (K : Set G) → f (push τ x) = f x

theorem rel_mapped (h : StableUnder K τ) (hx : raw x ∈ rel (K : Set G)) :
    raw (push τ x) ∈ rel (K : Set G) := by
  rw [raw_push]
  refine send_rel _ ?_ hx
  intro a ha
  exact ⟨τ a,h _ ha,fun y => push_shift _ _ _⟩

theorem adjust_relative (hτ : τ.comp τ = MonoidHom.id _) (hf : ∀ x, f (push τ x) = f x)
    (ht : Retracts D K) (hp : StableUnder D τ)
    (hk : Kills K (d+1) f) :
    ∃ r : Form G, Fixed K r ∧ (∀ x ∈ Degree G (d+1), r (raw x) = f x) ∧ Respects D d τ r := by
  obtain ⟨b,hb,hb'⟩ := primitive_of_kills hk
  let c := b.comp (push τ) - b
  have hc : Fixed D c := by
    intro a ha x
    simp only [c,LinearMap.sub_apply,LinearMap.comp_apply,push_shift,
      hb _ (ht.1 (hp _ ha)),hb _ (ht.1 ha)]
  have he : Closed d c := by
    intro x hx
    change b (push τ (raw x)) - b (raw x) = 0
    rw [← raw_push,hb' (push τ x) (send_degree _ hx),hb' _ hx,hf,sub_self]
  obtain ⟨v,hv,hv',hw⟩ := lift_retract ht hc he
  refine ⟨b + (1/2 : ℚ) • v,?_,?_,?_⟩
  · intro a ha x
    simp only [LinearMap.add_apply,LinearMap.smul_apply,hb _ ha,hv _ ha]
  · intro x hx
    rw [LinearMap.add_apply,LinearMap.smul_apply,hv' _ hx,hb' _ hx,smul_zero,add_zero]
  intro x hx hr
  rw [LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    hw _ hx hr,hw (push τ x) (send_degree _ hx) (rel_mapped hp hr)]
  have hh : push τ (push τ x) = x := by rw [push_push,hτ];exact send_id _
  simp only [c,LinearMap.sub_apply,LinearMap.comp_apply,hh,smul_eq_mul]
  ring

theorem shift_relative (hu : ∀ a ∈ K, u⁻¹ * a * u ∈ K) (hx : raw x ∈ rel (K : Set G)) :
    raw (shift u x) ∈ rel (K : Set G) := by
  rw [shift,raw_send]
  refine send_rel _ ?_ hx
  intro a ha
  refine ⟨_,hu a ha,fun y => ?_⟩
  change shift u (shift a y) = shift (u⁻¹*a*u) (shift u y)
  rw [← shift_mul,← shift_mul,← mul_assoc,mul_inv_cancel_left]

theorem adjust_pair (hu : move B u [a] = [b]) (ht : τ u = u)
    (hD : D ≤ T) (hn : ∀ z ∈ D, u * z * u⁻¹ ∈ D)
    (hf : Fixed (fixers B [a]) f) (he : Respects T d τ f) :
    Respects D d τ (faces (spread B [a] f) [a,b]) := by
  intro x hx hr
  let c := spread B [a] f
  have ha (x : Chain G) : c [a] x = f x := by
    have hh := spread_at hf 1 x
    rwa [move_one,shift_one] at hh
  have hb (x : Chain G) : c [b] (shift u x) = f x := by
    rw [← hu]
    exact spread_at hf u x
  have hD' : rel (D : Set G) ≤ rel (T : Set G) := rel_set hD
  have hh (x : Chain G) : c [b] x = f (shift u⁻¹ x) := by
    have hk := hb (shift u⁻¹ x)
    rwa [← shift_mul,inv_mul_cancel,shift_one] at hk
  have hn' : ∀ z ∈ D, (u⁻¹)⁻¹ * z * u⁻¹ ∈ D := by
    intro z hz
    rw [inv_inv]
    exact hn _ hz
  have hr' := shift_relative hn' hr
  rw [pair_face,LinearMap.sub_apply,LinearMap.sub_apply,ha,ha,hh,hh,he _ hx (hD' hr),
    ← show push τ (shift u⁻¹ x) = shift u⁻¹ (push τ x) from by rw [push_shift,map_inv,ht],
    he (shift u⁻¹ x) (send_degree _ hx) (hD' hr')]

#print axioms rel_mapped
#print axioms adjust_relative
#print axioms shift_relative
#print axioms adjust_pair

end WeightProof.Frame

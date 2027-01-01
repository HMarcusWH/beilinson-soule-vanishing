import PaintExact

/-!
Lift a closed cochain from a retract of a stabilizer. Agreement is needed only on cycles relative to the smaller group.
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

def Retracts (K U : Subgroup G) : Prop :=
  K ≤ U ∧ ∃ r : U →* K, ∀ b : U, b.val ∈ K → (r b).val = b.val

theorem agrees_relative (hi : Fixed K f) (hc : Closed d f) (r : G → G)
    (he : ∀ a ∈ K, ∀ x, r (x*a) = r x * a)
    (hx : x ∈ Degree G d) (hr : raw x ∈ rel (K : Set G)) : f (send r x) = f x := by
  have hh := hc _ (prism_mem r id hx)
  have hk : prism r id (raw x) ∈ rel (K : Set G) := by
    refine send_rel _ ?_ hr
    intro a ha
    exact ⟨a,ha,fun y => prism_natural r id (· * a) (· * a) (he a ha) (fun _ => rfl) y⟩
  rw [prism_boundary,send_id,map_sub,map_sub,fixed_rel hi hk,sub_zero,sub_eq_zero] at hh
  exact hh.symm

theorem lift_retract (hr : Retracts K U) (hi : Fixed K f) (hc : Closed d f) :
    ∃ b : Form G, Fixed U b ∧ Closed d b ∧
      ∀ x ∈ Degree G d, raw x ∈ rel (K : Set G) → b x = f x := by
  obtain ⟨hku,ρ,hρ⟩ := hr
  obtain ⟨r,he⟩ := transport_retraction U
  let R (x : G) := (ρ (r x)).val
  have hh (x : G) (a : U) : R (x*a.val) = R x * (ρ a).val := by
    unfold R
    rw [he,map_mul,Subgroup.coe_mul]
  refine ⟨f.comp (send R),?_,?_,?_⟩
  · intro a ha x
    let u : U := ⟨a,ha⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,shift,send_send,
      show R ∘ (· * a) = (· * (ρ u).val) ∘ R from funext (fun z => hh z u),← send_send]
    exact hi _ (ρ u).prop _
  · intro x hx
    rw [LinearMap.comp_apply,← raw_send]
    exact hc _ (send_degree _ hx)
  intro x hx hx'
  apply agrees_relative hi hc R _ hx hx'
  intro a ha y
  let u : U := ⟨a,hku ha⟩
  exact (hh y u).trans (congrArg (R y * ·) (hρ u ha))

theorem relative_finite [Finite K] (hd : 0 < d) (hi : Fixed K f) (hc : Closed d f) :
    Kills K d f := by
  let : Fintype K := Fintype.ofFinite _
  intro x hx hr
  obtain ⟨r,he⟩ := transport_retraction K
  obtain ⟨u,hu,hu',_⟩ := fill_finite hd (projected_cycle hx hr r he)
  obtain ⟨y,hy,hy'⟩ := projected_fill hx hr r he ⟨u,hu,hu'⟩
  have hh := fixed_rel hi hy'
  rwa [map_sub,hc _ hy,sub_zero] at hh

#print axioms agrees_relative
#print axioms lift_retract
#print axioms relative_finite

end WeightProof.Frame

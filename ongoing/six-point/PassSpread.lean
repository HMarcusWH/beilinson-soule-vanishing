import PassRelative

/-!
Natural vertical primitives by normalizing the quotient coordinate.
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


def fan (hs : Function.Surjective π) (f : Slat P → Form G) : Box G P :=
  Finsupp.linearCombination ℚ (fun s : Slat P =>
    (f s.core).comp (shift (Function.surjInv hs s.head⁻¹)))

theorem fan_one (hs : Function.Surjective π) (f : Slat P → Form G)
    (s : Slat P) (x : Chain G) : fan hs f (one s) x =
      f s.core (shift (Function.surjInv hs s.head⁻¹) x) := by
  rw [fan,one,Finsupp.linearCombination_single,one_smul]
  rfl

theorem fan_equiv (hs : Function.Surjective π) {f : Slat P → Form G}
    (hf : ∀ s, Fixed π.ker (f s)) : EquivBox π (fan hs f) := by
  intro a y x
  rw [expand y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h0 := N_send (one s) (π a)
  rw [send_one,N_one,N_one] at h0
  have he : (s.map (· * π a)).core = s.core := by
    exact Finsupp.single_left_injective (one_ne_zero : (1:ℚ) ≠ 0) h0
  let r := Function.surjInv hs
  have hr : ∀ u, π (r u) = u := Function.surjInv_eq hs
  let b := (r s.head⁻¹)⁻¹ * (a * r (s.head * π a)⁻¹)
  have hb : b ∈ π.ker := by
    change π _ = 1
    simp only [b,map_mul,map_inv,hr,inv_inv,mul_inv_rev,mul_inv_cancel_left,mul_inv_cancel]
  have hw := hf s.core b hb (shift (r s.head⁻¹) x)
  rw [← shift_mul,show r s.head⁻¹ * b = a * r (s.head * π a)⁻¹ from mul_inv_cancel_left _ _] at hw
  rw [shift,send_one,fan_one,fan_one,head_map,he,← shift_mul]
  rw [hw]

theorem primitive (hs : Function.Surjective π) (hh : EquivBox π h)
    (hk : ∀ y ∈ Degree P p, Kills π.ker q (h y)) : Integrable π p q h := by
  have aux (s : Slat P) : ∃ f : Form G, Fixed π.ker f ∧
      (s.len = p → ∀ x ∈ Degree G q, f (raw x) = h (one s) x) := by
    by_cases h0 : s.len = p
    · obtain ⟨f,hf,he⟩ := primitive_of_kills (hk _ (one_mem_degree h0))
      exact ⟨f,hf,fun _ => he⟩
    exact ⟨0,fun _ _ _ => rfl,fun y => False.elim (h0 y)⟩
  choose f hf he using aux
  refine ⟨fan hs f,fan_equiv hs hf,?_⟩
  intro y hy x hx
  refine eq_on_degree ((fan hs f).flip (raw x)) (h.flip x) ?_ hy
  intro s hl
  let a := Function.surjInv hs s.head⁻¹
  have ha : π a = s.head⁻¹ := Function.surjInv_eq hs _
  have ht := hh a (one s) x
  rw [ha,shift,send_one] at ht
  rw [LinearMap.flip_apply,fan_one,LinearMap.flip_apply]
  rw [show shift a (raw x) = raw (shift a x) from (raw_send _ _).symm,he s.core
    (by change (s.map (· * s.head⁻¹)).len = p;rw [len_map,hl]) (shift a x) (send_degree _ hx)]
  exact ht

#print axioms fan_one
#print axioms fan_equiv
#print axioms primitive

end WeightProof.Pass

import RayTransport

/-!
A retract of the one-mark stabilizer corrects a two-mark defect by half of its restriction. Both endpoints are treated equivariantly.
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

omit [Group G] in
theorem pair_face (h : Row G V) (a b : V) :
    faces h [a,b] = h [b] - h [a] := by simp [faces]

theorem pair_flip (hu : move B u [a,b] = [b,a]) :
    move B u [a] = [b] ∧ move B u [b] = [a] ∧ move B u [b,a] = [a,b] := by
  simp [move] at hu
  simp [move,hu.1,hu.2]

theorem pair_shift (hu : move B u [a,b] = [b,a])
    (hx : raw x ∈ rel (fixers B [a,b] : Set G)) :
    raw (shift u⁻¹ x) ∈ rel (fixers B [a,b] : Set G) := by
  rw [shift,raw_send]
  refine send_rel _ ?_ hx
  intro t ht
  change move B t [a,b] = [a,b] at ht
  have hh : u*t*u⁻¹ ∈ fixers B [a,b] := by
    change move B _ [a,b] = [a,b]
    have he := congrArg flip ht
    rw [move_flip] at he
    change move B t [b,a] = [b,a] at he
    rw [move_mul,move_mul,hu,he,← hu,← move_mul,mul_inv_cancel,move_one]
  refine ⟨_,hh,fun z => ?_⟩
  change shift u⁻¹ (shift t z) = shift (u*t*u⁻¹) (shift u⁻¹ z)
  rw [← shift_mul,← shift_mul,← mul_assoc,inv_mul_cancel_left]

theorem pair_corrector (hb : Base B 1 [a]) (hu : move B u [a,b] = [b,a])
    (hr : Retracts (fixers B [a,b]) (fixers B [a])) (hn : Natural B h)
    (ht : Closed d (faces h [a,b])) :
    ∃ c : Row G V, Natural B c ∧ (∀ L, Full B 1 L → Closed d (c L)) ∧
      ∀ x ∈ Degree G d, raw x ∈ rel (fixers B [a,b] : Set G) →
        c [a] x = faces h [a,b] x ∧ c [b] x = -faces h [a,b] x := by
  have hh := natural_faces hn
  obtain ⟨g,hg,hc,he⟩ := lift_retract hr (natural_fixed hh _) ht
  let c := spread B [a] g
  have h0 (x : Chain G) : c [a] x = g x := by
    have h' := spread_at hg 1 x
    rwa [move_one,shift_one] at h'
  have hc' := spread_natural hg
  refine ⟨c,hc',?_,?_⟩
  · intro K hk z hz
    obtain ⟨v,rfl⟩ := hb.2 K hk
    have hw := hc' v [a] (shift v⁻¹ (raw z))
    rw [← shift_mul,inv_mul_cancel,shift_one] at hw
    refine hw.trans ?_
    change c [a] (shift v⁻¹ (raw z)) = 0
    rw [h0,shift,← raw_send]
    exact hc _ (send_degree _ hz)
  intro x hx hr'
  refine ⟨(h0 x).trans (he _ hx hr'),?_⟩
  have hw := hc' u [a] (shift u⁻¹ x)
  rw [(pair_flip hu).1,← shift_mul,inv_mul_cancel,shift_one] at hw
  refine hw.trans ?_
  have h' := hh u [a,b] (shift u⁻¹ x)
  rw [hu,← shift_mul,inv_mul_cancel,shift_one] at h'
  rw [h0,he (shift u⁻¹ x) (send_degree _ hx) (pair_shift hu hr'),← h',pair_face,pair_face,
    LinearMap.sub_apply,LinearMap.sub_apply]
  abel

def corrected (h c : Row G V) : Row G V := fun L =>
  if L.length = 1 then h L + (1/2 : ℚ) • c L else 0

omit [Group G] in
theorem corrected_at (h c : Row G V) (a : V) :
    corrected h c [a] = h [a] + (1/2 : ℚ) • c [a] := by simp [corrected]

omit [Group G] in
theorem corrected_signed (h c : Row G V) : Signed (corrected h c) := by
  intro I x y L
  simp [corrected,show I.length + (L.length + 1 + 1) ≠ 1 by omega]

theorem corrected_natural {c : Row G V} (hn : Natural B h) (hc : Natural B c) :
    Natural B (corrected h c) := by
  intro u K z
  by_cases hk : K.length = 1
  · simp only [corrected,move_length,hk,ite_true,LinearMap.add_apply,LinearMap.smul_apply,
      hn u K z,hc u K z]
  simp [corrected,move_length,hk]

#print axioms pair_face
#print axioms pair_flip
#print axioms pair_shift
#print axioms pair_corrector
#print axioms corrected_at
#print axioms corrected_signed
#print axioms corrected_natural

end WeightProof.Frame

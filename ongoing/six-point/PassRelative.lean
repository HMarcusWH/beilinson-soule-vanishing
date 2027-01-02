import PassBox

/-!
Triviality of conjugation on kernel homology and comparison with relative cycles.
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


def Quiet (π : G →* P) :=
  ∀ (a : G) (d : ℕ), ∃ σ : π.ker →* π.ker, Acts a σ ∧ fwd d σ = LinearMap.id

def RelCycle (K : Subgroup G) (d : ℕ) (x : Chain G) :=
  x ∈ Degree G d ∧ raw x ∈ rel (K : Set G)

variable {K : Subgroup G} {x : Chain G} {f : Form G}

theorem reduce (hx : RelCycle K d x) (r : G → K)
    (he : ∀ a : G, ∀ b : K, r (a*b.val) = r a * b)
    (hf : Fixed K f) (hc : Closed d f) :
    f x = f (push K.subtype (N (send r x))) := by
  let g : G → G := K.subtype ∘ r
  have hp := hx.2
  have proj : prism g id (raw x) ∈ rel (K : Set G) := by
    refine send_rel _ ?_ hp
    intro a ha
    refine ⟨a,ha,fun y => ?_⟩
    have hh (v) : g (v * a) = g v * a := congrArg Subtype.val (he v ⟨a,ha⟩)
    exact prism_natural g id (· * a) (· * a) hh (fun _ => rfl) y
  have hm := hc _ (prism_mem g id hx.1)
  have hi : send g x = push K.subtype (send r x) := by
    unfold g
    rw [← send_send]
    rfl
  rw [prism_boundary,send_id,map_sub,fixed_rel hf proj,sub_zero,hi,map_sub,sub_eq_zero] at hm
  have hj := fixed_rel hf (normal_difference K (send r x))
  rw [map_sub,sub_eq_zero] at hj
  exact hm.trans hj.symm

theorem rel_shift (h : Quiet π) (a : G) (hx : RelCycle π.ker d x) :
    RelCycle π.ker d (shift a x) := by
  obtain ⟨σ,ha,_⟩ := h a d
  refine ⟨send_degree _ hx.1,?_⟩
  rw [shift,raw_send]
  refine send_rel (K := π.ker) (shift a) ?_ hx.2
  intro b hb
  refine ⟨a⁻¹*b*a,preserves ha _ hb,fun y => ?_⟩
  rw [← shift_mul,← shift_mul,← mul_assoc a,mul_inv_cancel_left]

theorem silent (h : Quiet π) (hf : Fixed π.ker f) (hc : Closed d f)
    (a : G) (hx : RelCycle π.ker d x) : f (shift a x) = f x := by
  obtain ⟨σ,ha,hs⟩ := h a d
  obtain ⟨r,he⟩ := transport_retraction π.ker
  have hz := projected_cycle hx.1 hx.2 r he
  let z : Cycle π.ker d := ⟨_,hz⟩
  have hh : push σ z.val - z.val ∈ Boundary π.ker d := by
    change (pushCycle d σ z - z).val ∈ Boundary π.ker d
    rw [← cl_zero,map_sub,← fwd_cl,hs,LinearMap.id_apply,sub_self]
  have hw := (Boundary _ _).add_mem (translated ha hx.1 hx.2 r he) hh
  change N (send r (shift a x)) - push σ z.val + (push σ z.val - z.val) ∈ _ at hw
  rw [sub_add_sub_cancel] at hw
  have hm := rel_shift h a hx
  obtain ⟨y,hy,ey⟩ := projected_fill ((Degree _ _).sub_mem hm.1 hx.1)
    (by rw [map_sub];exact (rel _).sub_mem hm.2 hx.2) r he (by rw [map_sub,map_sub];exact hw)
  have he' := fixed_rel hf ey
  rw [map_sub,map_sub,hc _ hy,sub_zero,sub_eq_zero] at he'
  exact he'

#print axioms reduce
#print axioms rel_shift
#print axioms silent

end WeightProof.Pass

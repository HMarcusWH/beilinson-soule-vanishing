import FrameExtend

/-!
Reflect boundaries from the ambient group through the pointwise
stabilizer of one marked point.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


variable {B : Design G V} {h g : Row G V} {L : List V}

variable {K : Subgroup G}

theorem retract_id (K : Subgroup G) : ∃ r : G → K,
    (∀ a : G, ∀ b : K, r (a*b.val) = r a*b) ∧ ∀ b : K, r b.val = b := by
  obtain ⟨r,he⟩ := transport_retraction K
  refine ⟨fun a => (r 1)⁻¹*r a,fun a b => by dsimp only; rw [he,mul_assoc],?_⟩
  intro b
  have hh := he 1 b
  rw [one_mul] at hh
  dsimp only
  rw [hh,inv_mul_cancel_left]

theorem fixed_push {f : Form G} (hf : Fixed K f) (z : Chain K) :
    f (push K.subtype (N z)) = f (push K.subtype z) := by
  have hh := fixed_rel hf (Shear.normal_difference K z)
  rwa [map_sub,sub_eq_zero] at hh

theorem form_lift {f : Form K} (hf : Global f) (hc : Closed d f) :
    ∃ b : Form G, Fixed K b ∧ Closed d b ∧ ∀ x : Chain K, b (push K.subtype x) = f x := by
  obtain ⟨r,he,hr⟩ := retract_id K
  refine ⟨f.comp (send r),?_,?_,?_⟩
  · intro a ha x
    let u : K := ⟨a,ha⟩
    have hh : r ∘ (· * a) = (· * u) ∘ r := funext (fun z => he z u)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,shift,send_send,hh,← send_send]
    exact hf u _
  · intro x hx
    rw [LinearMap.comp_apply,← raw_send]
    exact hc _ (send_degree _ hx)
  intro x
  change f (send r (send K.subtype x)) = _
  rw [send_send,show r ∘ K.subtype = id from funext hr,send_id]

theorem reflect_boundary (hd : 0 < d) (hr : room B (d+1)) (hs : Exchanges B (d+1))
    (hb : Base B 1 L) {x : Chain (fixers B L)} (hx : x ∈ Cycle _ d)
    (hy : push (fixers B L).subtype x ∈ Boundary G d) :
    x ∈ Boundary _ d := by
  let K := fixers B L
  let W := Boundary K d
  change x ∈ W
  rw [← Submodule.Quotient.mk_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro ℓ
  let f : Form K := ℓ.comp (W.mkQ.comp N)
  have hf : Global f := by
    intro a y
    simp only [f,shift,LinearMap.comp_apply,N_send]
  have hc : Closed d f := by
    intro y ht
    have h : N (raw y) ∈ W := by rw [← bd_eq];exact ⟨N y,N_graded ht,bd_N y⟩
    change ℓ (W.mkQ (N (raw y))) = 0
    rw [show W.mkQ (N (raw y)) = 0 from (Submodule.Quotient.mk_eq_zero W).mpr h,map_zero]
  obtain ⟨g,hg,hg',hg''⟩ := form_lift hf hc
  obtain ⟨b,c,hb',hc',hi,he⟩ := extend_fixed hd hr hs hb hg hg'
  have hz : b (push K.subtype x) = 0 := by
    obtain ⟨t,ht,et⟩ := hy
    rw [← et,bd_eq,global_N hb']
    exact hc' _ (graded_le ht)
  have hx' : push K.subtype x ∈ Degree G d := send_degree _ (graded_le hx.1)
  change Fixed K c at hi
  rw [he _ hx',hg'',raw_push,← fixed_push hi,← bd_eq,
    show bd x = 0 from hx.2,map_zero,map_zero,sub_zero] at hz
  change ℓ (W.mkQ (N x)) = 0 at hz
  rw [N_eq hx.1] at hz
  exact hz

theorem stabilizer_inj (hd : 0 < d) (hr : room B (d+1)) (hs : Exchanges B (d+1))
    (hb : Base B 1 L) : Function.Injective (fwd d (fixers B L).subtype) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := cl_surj d x
  rw [fwd_cl,cl_zero] at hx
  rw [cl_zero]
  exact reflect_boundary hd hr hs hb z.property hx

#print axioms retract_id
#print axioms fixed_push
#print axioms form_lift
#print axioms reflect_boundary
#print axioms stabilizer_inj

end WeightProof.Frame

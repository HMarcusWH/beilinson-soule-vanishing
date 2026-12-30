module

public import Research.Transport
public import WeightProof.FiniteStage

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof

namespace BeilinsonSoule.Transport

open scoped Classical

variable {G H : Type} [Group G] [Group H] {d : ℕ}

/-- A finite orbit under a twisted conjugation action suffices. -/
theorem finite_orbit (f g : G →* H) (b : H)
    (orb : (Set.range fun x => g x * b * (f x)⁻¹).Finite) (d : ℕ) :
    fwd d f = fwd d g := by
  let S := Set.range fun x => g x * b * (f x)⁻¹
  let _ : Fintype S := orb.fintype
  let _ : Nonempty S := ⟨⟨_,Set.mem_range_self (1:G)⟩⟩
  let t (a : G) (x : S) : S := ⟨g a * x.val * (f a)⁻¹, by
    obtain ⟨x,u,rfl⟩ := x
    exact ⟨a * u, by simp only [map_mul,mul_inv_rev,mul_assoc]⟩⟩
  have inv (a c : G) (h : a * c = 1) (x : S) : t a (t c x) = x := by
    apply Subtype.ext
    change g a * (g c * x.val * (f c)⁻¹) * (f a)⁻¹ = x.val
    rw [← mul_assoc,← mul_assoc,← map_mul,h,map_one,one_mul,
      mul_assoc,← mul_inv_rev,← map_mul,h,map_one,inv_one,mul_one]
  let e (a : G) : Equiv.Perm S :=
    ⟨t a,t a⁻¹,inv _ _ (inv_mul_cancel a),inv _ _ (mul_inv_cancel a)⟩
  refine finite_transport f g (fun x : S => x.val) e (fun a x => ?_) d
  change _ = g a * x.val * (f a)⁻¹ * f a
  rw [inv_mul_cancel_right]

/-- Every finite set of elements has a common fixed coset. -/
def CommonFixed (U : Subgroup H) : Prop :=
  ∀ T : Finset H, ∃ h : H, ∀ a ∈ T, h⁻¹ * a * h ∈ U

/-- Two fixed cosets of a finitely generated subgroup of U can be
joined by a transporter with finite conjugation orbit. -/
def Virtual (U : Subgroup H) : Prop :=
  ∀ (T : Finset U) (h : H), (∀ a ∈ T, h⁻¹ * a.val * h ∈ U) →
    ∃ c : H, h⁻¹ * c ∈ U ∧
      (Set.range fun a : Subgroup.closure (T : Set U) =>
        a.val.val * c * a.val.val⁻¹).Finite

theorem finite_orbit_into (U : Subgroup H) (f g : G →* U) (h c : H)
    (hc : h⁻¹ * c ∈ U)
    (he : ∀ a, (g a).val = h⁻¹ * (f a).val * h)
    (hf : (Set.range fun a => (f a).val * c * (f a).val⁻¹).Finite) (d : ℕ) :
    fwd d f = fwd d g := by
  apply finite_orbit f g ⟨h⁻¹ * c,hc⟩ _ d
  refine Set.Finite.of_finite_image ?_ (Set.injOn_of_injective (f:=U.subtype) U.subtype_injective)
  refine (hf.image (h⁻¹ * ·)).subset ?_
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
  refine ⟨_,Set.mem_range_self a,?_⟩
  change h⁻¹ * ((f a).val * c * (f a).val⁻¹) =
    (g a).val * (h⁻¹ * c) * (f a).val⁻¹
  rw [he,mul_assoc (h⁻¹ * _),mul_inv_cancel_left]
  simp only [mul_assoc]

theorem into_push_inj (U : Subgroup H) :
    Function.Injective (push U.subtype) :=
  push_inj U.subtype _ (Function.leftInverse_invFun U.subtype_injective)

theorem lift_chain (U : Subgroup H) {x : Chain H} (hx : x ∈ Graded H d)
    (hU : ∀ a ∈ labels x, a ∈ U) :
    ∃ y ∈ Graded U d, push U.subtype y = x := by
  let r : H → U := Function.invFun U.subtype
  have hr : Function.LeftInverse r U.subtype :=
    Function.leftInverse_invFun U.subtype_injective
  refine ⟨send r x,send_graded r ((congrArg r (map_one U.subtype).symm).trans (hr 1)) hx,?_⟩
  change send U.subtype (send r x) = x
  rw [send_send]
  exact send_fixed _ x (fun a ha =>
    congrArg U.subtype (hr ⟨a,hU a ha⟩))

theorem lift_cycle (U : Subgroup H) (x : Cycle H d)
    (hU : ∀ a ∈ labels x.val, a ∈ U) :
    ∃ y : Cycle U d, pushCycle d U.subtype y = x := by
  obtain ⟨y,hy,he⟩ := lift_chain U x.prop.1 hU
  have h : bd y = 0 := by
    apply into_push_inj U
    rw [← bd_push,he,map_zero]
    exact x.prop.2
  exact ⟨⟨y,hy,h⟩,Subtype.ext he⟩

def conjugate (h : H) : H →* H := (MulAut.conj h⁻¹).toMonoidHom

theorem conjugate_apply (h x : H) : conjugate h x = h⁻¹ * x * h := by
  change h⁻¹ * x * (h⁻¹)⁻¹ = _
  rw [inv_inv]

theorem lift_conjugate (U : Subgroup H) (h : H) {x : Chain H} (hx : x ∈ Graded H d)
    (hU : ∀ a ∈ labels x, h⁻¹ * a * h ∈ U) :
    ∃ y ∈ Graded U d, push U.subtype y = push (conjugate h) x := by
  let V := U.comap (conjugate h)
  let t : V →* U := ((conjugate h).comp V.subtype).codRestrict U (fun x => x.prop)
  obtain ⟨z,hz,he⟩ := lift_chain V hx fun a ha => by
    change conjugate h a ∈ U
    rw [conjugate_apply]; exact hU a ha
  refine ⟨push t z,push_graded t hz,?_⟩
  rw [← he,push_push,push_push]
  rfl

theorem pointed_injective (U : Subgroup H) (common : CommonFixed U)
    (virt : Virtual U) (d : ℕ) :
    Function.Injective (fwd d U.subtype) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨z,rfl⟩ := cl_surj d x
  rw [fwd_cl,cl_zero] at hx
  obtain ⟨w,hw,ew⟩ := hx
  let T := labels z.val
  let V := Subgroup.closure (T : Set U)
  obtain ⟨y,ey⟩ := lift_cycle V z (fun a ha => Subgroup.subset_closure ha)
  obtain ⟨h,hh⟩ := common (labels w ∪ T.image U.subtype)
  have ht (a : U) (ha : a ∈ T) : h⁻¹ * a.val * h ∈ U :=
    hh _ (Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ ha)))
  obtain ⟨c,hc,hf⟩ := virt T h ht
  let m := (conjugate h).comp U.subtype
  have le : V ≤ U.comap m := by
    refine (Subgroup.closure_le _).mpr fun a ha => ?_
    change conjugate h a.val ∈ U
    rw [conjugate_apply]; exact ht a ha
  let g : V →* U := (m.comp V.subtype).codRestrict U (fun x => le x.prop)
  have t := finite_orbit_into U V.subtype g h c hc
    (fun a => conjugate_apply h a.val.val) hf d
  rw [← ey,← fwd_cl,t,fwd_cl,cl_zero]
  obtain ⟨v,hv,ev⟩ := lift_conjugate U h hw fun a ha => hh _ (Finset.mem_union.mpr (.inl ha))
  refine ⟨v,hv,?_⟩
  apply into_push_inj U
  rw [← bd_push,ev,bd_push,ew,← ey]
  simp only [coe_pushCycle,push_push]
  rfl

theorem pointed_surjective (U : Subgroup H) (common : CommonFixed U) (d : ℕ) :
    Function.Surjective (fwd d U.subtype) := by
  intro x
  obtain ⟨z,rfl⟩ := cl_surj d x
  obtain ⟨h,hh⟩ := common (labels z.val)
  obtain ⟨y,hy,ey⟩ := lift_conjugate U h z.prop.1 hh
  have e : bd y = 0 := by
    apply into_push_inj U
    rw [← bd_push,ey,bd_push,show bd z.val = 0 from z.prop.2,map_zero,map_zero]
  have t : fwd d (conjugate h) = fwd d (.id H) := by
    apply fwd_conj _ _ h
    intro a
    rw [conjugate_apply,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
    rfl
  refine ⟨cl d ⟨y,hy,e⟩,?_⟩
  rw [← fwd_id (cl d z),← t,fwd_cl,fwd_cl]
  exact congrArg (cl d) (Subtype.ext ey)

theorem pointed_bijective (U : Subgroup H) (common : CommonFixed U)
    (virt : Virtual U) (d : ℕ) :
    Function.Bijective (fwd d U.subtype) :=
  ⟨pointed_injective U common virt d,pointed_surjective U common d⟩

end BeilinsonSoule.Transport

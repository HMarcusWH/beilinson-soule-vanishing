import TrilogPentagons

/-!
A finite list of five-term witnesses verifies descent of the differential through the 22-term relation.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace WeightProof.Trilog

/- Four types of five-term witnesses, with no division by a complement. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {a b c d e x y z u v w : F} {B : k → V} {C : F → V}


structure ValidArgs (x y z u v w : F) : Prop where
  hx : x ≠ 0
  hy : y ≠ 0
  hz : z ≠ 0
  hu : u ≠ 0
  hv : v ≠ 0
  hw : w ≠ 0
  eu : u = U x z
  ev : v = U y x
  ew : w = U z y

theorem valid_rotate (t : ValidArgs x y z u v w) : ValidArgs y z x v w u :=
  ⟨t.hy,t.hz,t.hx,t.hv,t.hw,t.hu,t.ev,t.ew,t.eu⟩

theorem row_a (h : Dilog C) (t : ValidArgs x y z u v w) :
    C (-x*y*z) - C (-w*x/u) + C (w/(u*y*z)) - C (w/(y*z)) + C u = 0 := by
  obtain ⟨hx,hy,hz,hu,hv,hw,eu,ev,ew⟩ := t
  have ht : w/(y*z) = w/(u*y*z)*u := by field_simp
  rw [ht]
  apply five h
  · field_simp
  · field_simp
    rw [eu,ew]; unfold U; ring

theorem row_b (h : Dilog C) (t : ValidArgs x y z u v w) :
    C u - C z - C (u/z) + C (u/(z*x)) + C x = 0 := by
  obtain ⟨hx,hy,hz,hu,hv,hw,eu,ev,ew⟩ := t
  have ht := five h (x := u) (y := z) (z := z/u) (w := x)
    (by field_simp) (by rw [eu];unfold U;ring)
  rw [show z/u*x = (u/(z*x))⁻¹ from by rw [inv_div,div_mul_eq_mul_div],
    h.inv _ (div_ne_zero hu (mul_ne_zero hz hx)),
    show z/u = (u/z)⁻¹ from by rw [inv_div],h.inv _ (div_ne_zero hu hz)] at ht
  simpa only [sub_eq_add_neg,neg_neg] using ht

theorem row_c (h : Dilog C) (t : ValidArgs x y z u v w) :
    C (w/(u*y)) - C (w/(y*z)) + C (u/z) - C v - C (u/(v*z)) = 0 := by
  obtain ⟨hx,hy,hz,hu,hv,hw,eu,ev,ew⟩ := t
  have ht := five h (x := w/(u*y)) (y := w/(y*z)) (z := u/z) (w := v*z/u)
    (by field_simp) (by field_simp;rw [eu,ev,ew];unfold U;ring)
  rw [show u/z*(v*z/u) = v from by field_simp,
    show v*z/u = (u/(v*z))⁻¹ from by rw [inv_div],
    h.inv _ (div_ne_zero hu (mul_ne_zero hv hz))] at ht
  simpa only [sub_eq_add_neg] using ht

theorem row_d (h : Dilog C) (t : ValidArgs x y z u v w) :
    C (-w*x/u) + C (-u*y/v) + C (v/(w*x*y)) - C (v/(w*x)) + C y = 0 := by
  obtain ⟨hx,hy,hz,hu,hv,hw,eu,ev,ew⟩ := t
  have ht := five h (x := -w*x/u) (y := (-u*y/v)⁻¹) (z := v/(w*x*y)) (w := y)
    (by field_simp) (by field_simp;rw [eu,ev,ew];unfold U;ring)
  rw [show v/(w*x*y)*y = v/(w*x) from by field_simp,
    h.inv _ (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hu) hy) hv)] at ht
  simpa only [sub_eq_add_neg,neg_neg] using ht

end

/- The six logarithmic coefficients are obtained by cycling two three-row certificates. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {a b c d e x y z u v w : F} {B : k → V} {C : F → V}

def coeff_x (C : F → V) (x y z u v w : F) :=
  C (-x*y*z) - C (u/(z*x)) + C (-w*x/u) + C x - C (v/(x*y)) + C (v/x) +
    C (u/(v*z*x)) - C (v/(w*x)) + C (v/(w*x*y))

def coeff_u (C : F → V) (x y z u v w : F) :=
  C u + C (u/(z*x)) - C (w/(u*y)) - C (u/z) - C (-w*x/u) + C (w/(u*y*z)) +
    C (u/(v*z)) + C (-u*y/v) - C (u/(v*z*x))

theorem coeff_x_zero (h : Dilog C) (t : ValidArgs x y z u v w) :
    coeff_x C x y z u v w = 0 := by
  have ha := row_a h (valid_rotate t)
  have hb := row_b h (valid_rotate t)
  have hd := row_d h t
  rw [show -y*z*x = -x*y*z from by ring] at ha
  have he := sub_eq_zero.mpr (((congrArg₂ (· + ·) ha hd).trans (zero_add _)).trans hb.symm)
  exact (show coeff_x C x y z u v w = _ from by unfold coeff_x;abel).trans he

theorem coeff_u_zero (h : Dilog C) (t : ValidArgs x y z u v w) :
    coeff_u C x y z u v w = 0 := by
  have ha := row_a h t
  have hb := row_a h (valid_rotate t)
  have hc := row_c h t
  rw [show -y*z*x = -x*y*z from by ring] at hb
  have he := sub_eq_zero.mpr ((sub_eq_zero.mpr (ha.trans hb.symm)).trans hc.symm)
  exact (show coeff_u C x y z u v w = _ from by unfold coeff_u;abel).trans he

end

/- Detect the Bloch differential by all bilinear symbols, with a logarithmic second slot. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {a b c d e x y z u v w : F} {B : k → V} {C : F → V}

variable {P : F → F → V}

structure SymbolPair (P : F → F → V) : Prop where
  first : Dilog P
  zero : ∀ s, P s 0 = 0
  mul : ∀ s x y, x ≠ 0 → y ≠ 0 → P s (x*y) = P s x + P s y
  neg : ∀ s x, P s (-x) = P s x

def onDiag (P : F → F → V) (x : F) := P x x

theorem log_one (h : SymbolPair P) (s : F) : P s 1 = 0 := by
  have he := h.mul s 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at he
  exact (add_left_cancel (he.symm.trans (add_zero _).symm))

theorem log_inv (h : SymbolPair P) (s x : F) (hx : x ≠ 0) : P s x⁻¹ = -P s x :=
  add_eq_zero_iff_eq_neg.mp (by rw [← h.mul _ _ _ (inv_ne_zero hx) hx,inv_mul_cancel₀ hx,log_one h])

theorem log_div (h : SymbolPair P) (s x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    P s (x/y) = P s x - P s y := by
  rw [div_eq_mul_inv,h.mul _ _ _ hx (inv_ne_zero hy),log_inv h _ _ hy,sub_eq_add_neg]

theorem diagonal_simple (h : SymbolPair P) : Simple (onDiag P) := by
  refine ⟨h.zero _,?_,?_⟩
  · intro x hx
    rw [onDiag,onDiag,h.first.inv _ hx,Pi.neg_apply,log_inv h _ _ hx,neg_neg]
  · intro x hx hn
    have hu := sub_ne_zero.mpr hn
    have he : 1-1/x = (x-1)/x := by rw [sub_div,div_self hx]
    have hv : P (1-1/x) = P x := by rw [one_div,h.first.sub,h.first.inv x hx,neg_neg]
    unfold onDiag
    rw [h.first.sub,hv,he,log_div h _ _ _ hu hx,← neg_sub 1 x,h.neg,
      Pi.neg_apply,log_one h]
    abel

end

/- The differential kills the 22-term relation over every field. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {a b c d e x y z u v w : F} {B : k → V} {C : F → V}

variable {P : F → F → V}

set_option maxHeartbeats 3200000 in
theorem log_expand (h : SymbolPair P) (t : ValidArgs x y z u v w) :
    defect (onDiag P) x y z u v w =
      coeff_x P x y z u v w x + coeff_x P y z x v w u y + coeff_x P z x y w u v z +
      coeff_u P x y z u v w u + coeff_u P y z x v w u v + coeff_u P z x y w u v w := by
  obtain ⟨hx,hy,hz,hu,hv,hw,_,_,_⟩ := t
  unfold defect positive negative onDiag coeff_x coeff_u
  rw [show -y*z*x = -x*y*z from by ring,show -z*x*y = -x*y*z from by ring]
  simp only [Pi.add_apply,Pi.sub_apply,log_one h,smul_zero]
  rw [h.mul _ _ _ (mul_ne_zero (neg_ne_zero.mpr hx) hy) hz,
    h.mul _ _ _ (neg_ne_zero.mpr hx) hy,h.neg]
  rw [log_div h _ _ _ hu (mul_ne_zero hz hx),log_div h _ _ _ hw (mul_ne_zero hu hy),
    log_div h _ _ _ (mul_ne_zero (neg_ne_zero.mpr hw) hx) hu,log_div h _ _ _ hu hz,
    log_div h _ _ _ hw (mul_ne_zero (mul_ne_zero hu hy) hz)]
  rw [log_div h _ _ _ hv (mul_ne_zero hx hy),log_div h _ _ _ hu (mul_ne_zero hv hz),
    log_div h _ _ _ (mul_ne_zero (neg_ne_zero.mpr hu) hy) hv,log_div h _ _ _ hv hx,
    log_div h _ _ _ hu (mul_ne_zero (mul_ne_zero hv hz) hx)]
  rw [log_div h _ _ _ hw (mul_ne_zero hy hz),log_div h _ _ _ hv (mul_ne_zero hw hx),
    log_div h _ _ _ (mul_ne_zero (neg_ne_zero.mpr hv) hz) hw,log_div h _ _ _ hw hy,
    log_div h _ _ _ hv (mul_ne_zero (mul_ne_zero hw hx) hy)]
  simp only [h.mul _ _ _ (mul_ne_zero hu hy) hz,h.mul _ _ _ (mul_ne_zero hv hz) hx,
    h.mul _ _ _ (mul_ne_zero hw hx) hy,h.mul _ _ _ hz hx,h.mul _ _ _ hx hy,h.mul _ _ _ hy hz,
    h.mul _ _ _ hu hy,h.mul _ _ _ hv hz,h.mul _ _ _ hw hx,h.mul _ _ _ (neg_ne_zero.mpr hw) hx,
    h.mul _ _ _ (neg_ne_zero.mpr hu) hy,h.mul _ _ _ (neg_ne_zero.mpr hv) hz,h.neg]
  abel

theorem onDiag_valid (h : SymbolPair P) : Valid (onDiag P) := by
  refine ⟨diagonal_simple h,?_⟩
  intro x y z hx hy hz hu hv hw
  have t : ValidArgs x y z (U x z) (U y x) (U z y) :=
    ⟨hx,hy,hz,hu,hv,hw,rfl,rfl,rfl⟩
  have he := log_expand h t
  have t' := valid_rotate t
  have t'' := valid_rotate t'
  rw [coeff_x_zero h.first t,coeff_x_zero h.first t',coeff_x_zero h.first t'',
      coeff_u_zero h.first t,coeff_u_zero h.first t',coeff_u_zero h.first t''] at he
  simp only [Pi.zero_apply,zero_add,defect,sub_eq_zero] at he
  exact he

end

#print axioms valid_rotate
#print axioms row_a
#print axioms row_b
#print axioms row_c
#print axioms row_d
#print axioms coeff_x_zero
#print axioms coeff_u_zero
#print axioms log_one
#print axioms log_inv
#print axioms log_div
#print axioms diagonal_simple
#print axioms log_expand
#print axioms onDiag_valid

end WeightProof.Trilog

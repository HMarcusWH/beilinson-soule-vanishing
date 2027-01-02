import TrilogQuotient

/-!
Dilogarithm identities specialize under arbitrary places.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace WeightProof.Trilog

/- A pentagon presentation for the weight-two symbols. Zero and unit arguments are allowed. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {a b c d e x y z u v w : F} {B : k → V} {C : F → V}

structure Pentagon (a b c d e : F) : Prop where
  ea : 1-a = e*b
  ab : 1-b = a*c
  bc : 1-c = b*d
  cd : 1-d = c*e
  de : 1-e = d*a

def PentSum (C : F → V) (a b c d e : F) := C a + C b + C c + C d + C e = 0

structure Dilog (C : F → V) : Prop where
  zero : C 0 = 0
  inv : ∀ x, x ≠ 0 → C x⁻¹ = -C x
  sub : ∀ x, C (1-x) = -C x
  pent : ∀ a b c d e, Pentagon a b c d e → PentSum C a b c d e

theorem dilog_one (h : Dilog C) : C 1 = 0 := by
  simpa only [sub_zero,h.zero,neg_zero] using h.sub 0

theorem rotate_pent (p : Pentagon a b c d e) : Pentagon b c d e a :=
  ⟨p.ab,p.bc,p.cd,p.de,p.ea⟩

omit [Field F] in
theorem rotate_sum : PentSum C a b c d e ↔ PentSum C b c d e a := by
  unfold PentSum
  rw [show C a + C b + C c + C d + C e = C b + C c + C d + C e + C a from by abel]

theorem five (h : Dilog C) (h1 : x*z = y) (h2 : (1-y)*w = 1-x) :
    C x - C y + C z - C (z*w) + C w = 0 := by
  have p : Pentagon x (1-y) z (1-z*w) w := by
    constructor
    · rw [mul_comm,h2]
    · rw [h1,sub_sub_cancel]
    · linear_combination z*h2 - h1
    · rw [sub_sub_cancel]
    · linear_combination -h2 + w*h1
  have he := h.pent _ _ _ _ _ p
  rw [PentSum,h.sub,h.sub,← sub_eq_add_neg,← sub_eq_add_neg] at he
  exact he

end

/- If one pentagon entry specializes to zero, its neighbours cancel by inversion and its opposite pair cancels by complementation. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {a b c d e x y z u v w : F} {B : k → V} {C : F → V}

theorem dil_inv (h : Dilog B) (R : Place F k) (x : F) (hx : x ≠ 0) :
    sp R B x⁻¹ = -sp R B x := by
  rcases trichotomy R x with hs | hs | hs
  · rw [sp_at B hs,h.zero,sp,ite_eq_right (small_inv hs hx),neg_zero]
  · rw [sp_at B (at_inv (at_def hs.1) hs.2),sp_at B (at_def hs.1),h.inv _ hs.2]
  · have hh := small_inv hs (inv_ne_zero hx)
    rw [inv_inv] at hh
    rw [sp_at B hs,h.zero,sp,ite_eq_right hh,neg_zero]

theorem dil_sub (h : Dilog B) (R : Place F k) (x : F) :
    sp R B (1-x) = -sp R B x := by
  by_cases hx : R.ok x
  · rw [sp_at B (at_sub (at_one R) (at_def hx)),sp_at B (at_def hx),h.sub]
  have hy : ¬ R.ok (1-x) := by
    intro hy
    have hu := at_sub (at_one R) (at_def hy)
    rw [sub_sub_cancel] at hu
    exact hx hu.1
  rw [sp,sp,ite_eq_right hy,ite_eq_right hx,neg_zero]

theorem partner_inv (h : Dilog B) (hs : At R (e*b) 1) : sp R B e = -sp R B b := by
  have hb : b ≠ 0 := by
    intro he
    rw [he,mul_zero] at hs
    exact one_ne_zero (hs.2.symm.trans R.zero.2)
  calc
    _ = sp R B ((e*b)*b⁻¹) := by rw [mul_inv_cancel_right₀ hb]
    _ = _ := (same B hs b⁻¹).trans (dil_inv h R b hb)

theorem pent_small (h : Dilog B) (p : Pentagon a b c d e) (ha : At R a 0) :
    PentSum (sp R B) a b c d e := by
  have hu := one_minus ha
  rw [p.ea] at hu
  have hv := partner_inv h hu
  have hw : sp R B c + sp R B d = 0 := by
    by_cases hc : R.ok c
    · have h1 := one_minus (at_small ha hc)
      rw [← p.ab,sub_sub_cancel] at h1
      have hh := same B h1 d
      rw [← p.bc,dil_sub h R] at hh
      rw [← hh,add_neg_cancel]
    by_cases hd : R.ok d
    · have h1 := one_minus (at_small ha hd)
      rw [mul_comm a d,← p.de,sub_sub_cancel] at h1
      have hh := same B h1 c
      rw [mul_comm e c,← p.cd,dil_sub h R] at hh
      rw [← hh,neg_add_cancel]
    rw [sp,sp,ite_eq_right hc,ite_eq_right hd,add_zero]
  rw [PentSum,sp_at B ha,h.zero,hv,add_assoc _ (sp R B c),hw]
  abel

end

/- Either some entry is small, every entry is a pole, or one integral entry propagates round the pentagon. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {a b c d e x y z u v w : F} {B : k → V} {C : F → V}

theorem pent_reduce (h : Dilog B) (p : Pentagon a b c d e)
    (ha : R.ok a) (hb : R.ok b) (hc : R.ok c) (hd : R.ok d) (he : R.ok e) :
    PentSum (sp R B) a b c d e := by
  have hh {x y z : F} (hx : R.ok x) (hy : R.ok y) (hz : R.ok z) (hu : 1-x = y*z) :
      1-R.r x = R.r y*R.r z :=
    (at_sub (at_one R) (at_def hx)).2.symm.trans ((congrArg R.r hu).trans (R.mul hy hz).2)
  rw [PentSum,sp_at B (at_def ha),sp_at B (at_def hb),sp_at B (at_def hc),
    sp_at B (at_def hd),sp_at B (at_def he)]
  exact h.pent _ _ _ _ _ ⟨hh ha he hb p.ea,hh hb ha hc p.ab,
    hh hc hb hd p.bc,hh hd hc he p.cd,hh he hd ha p.de⟩

theorem pent_next (h : Dilog B) (p : Pentagon a b c d e)
    (hf : ¬ PentSum (sp R B) a b c d e) (ha : R.ok a) : R.ok b := by
  have hm : ¬ At R e 0 :=
    fun ht => hf (rotate_sum.mp (pent_small h (rotate_pent (rotate_pent
      (rotate_pent (rotate_pent p)))) ht))
  have he : e ≠ 0 := fun hh => hm (hh.symm ▸ at_zero R)
  have hh := (at_sub (at_one R) (at_def ha)).1
  rw [p.ea] at hh
  simpa only [inv_mul_cancel_left₀ he] using (R.mul (inv_ok hm) hh).1

theorem pent_step (h : Dilog B) (p : Pentagon a b c d e)
    (hf : ¬ PentSum (sp R B) a b c d e) : ¬ R.ok a := by
  intro ha
  have hb := pent_next h p hf ha
  have h1 := rotate_pent p
  have n1 := mt rotate_sum.mpr hf
  have hc := pent_next h h1 n1 hb
  have h2 := rotate_pent h1
  have n2 := mt rotate_sum.mpr n1
  have hd := pent_next h h2 n2 hc
  have he := pent_next h (rotate_pent h2) (mt rotate_sum.mpr n2) hd
  exact hf (pent_reduce h p ha hb hc hd he)

theorem pent_specializes (h : Dilog B) (R : Place F k) (p : Pentagon a b c d e) :
    PentSum (sp R B) a b c d e := by
  by_contra hf
  have ha := pent_step h p hf
  have h1 := rotate_pent p
  have n1 := mt rotate_sum.mpr hf
  have hb := pent_step h h1 n1
  have h2 := rotate_pent h1
  have n2 := mt rotate_sum.mpr n1
  have hc := pent_step h h2 n2
  have h3 := rotate_pent h2
  have n3 := mt rotate_sum.mpr n2
  have hd := pent_step h h3 n3
  have he := pent_step h (rotate_pent h3) (mt rotate_sum.mpr n3)
  exact hf (by simp only [PentSum,sp,ite_eq_right ha,ite_eq_right hb,ite_eq_right hc,
    ite_eq_right hd,ite_eq_right he,add_zero])

theorem dilog_specializes (h : Dilog B) (R : Place F k) : Dilog (sp R B) :=
  ⟨(sp_at B (at_zero R)).trans h.zero,dil_inv h R,dil_sub h R,
    fun _ _ _ _ _ => pent_specializes h R⟩

end

#print axioms dilog_one
#print axioms rotate_pent
#print axioms rotate_sum
#print axioms five
#print axioms dil_inv
#print axioms dil_sub
#print axioms partner_inv
#print axioms pent_small
#print axioms pent_reduce
#print axioms pent_next
#print axioms pent_step
#print axioms pent_specializes
#print axioms dilog_specializes

end WeightProof.Trilog

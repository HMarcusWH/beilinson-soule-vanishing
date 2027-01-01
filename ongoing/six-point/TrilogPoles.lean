import TrilogResidue

/-!
When the diagonal entries include both a zero and a pole, the elementary identities alone suffice.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace WeightProof.Trilog

/- Mixed charts have a numerator reducing to zero and a denominator reducing to zero. Quotients with residue one can be removed even when the remaining factor is unbounded. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {x y z : F} {a b c d : Point F} {B : k → V} {s t : k}

theorem at_one_div (h : At R x 1) (h' : At R y 1) : At R (x/y) 1 := by
  simpa only [div_one] using at_div h h' one_ne_zero

theorem at_one_mul (h : At R x 1) (h' : At R y 1) : At R (x*y) 1 := by
  simpa only [mul_one] using at_mul h h'

theorem inv_ok (h : ¬ At R x 0) : R.ok x⁻¹ := by
  rcases trichotomy R x with hs | hs | hs
  · exact (h hs).elim
  · exact (live_inv hs).1
  exact hs.1

theorem complement_p (h : a.p+a.q = 1) (h' : At R a.q 0) : At R a.p 1 := by
  rw [eq_sub_of_add_eq h]
  exact one_minus h'

theorem complement_q (h : a.p+a.q = 1) (h' : At R a.p 0) : At R a.q 1 := by
  rw [eq_sub_of_add_eq' h]
  exact one_minus h'

theorem shift_ok (h : a.p+a.q = 1) (h' : ¬ At R a.q 0) : R.ok (a.p/a.q) := by
  have he := at_sub (at_def (inv_ok h')) (at_one R)
  have he' : a.p/a.q = a.q⁻¹-1 := by
    rw [eq_sub_of_add_eq h,sub_div,div_self a.hq,one_div]
  rw [he']
  exact he.1

theorem at_neg_zero (h : At R x 0) : At R (-x) 0 := by
  simpa only [neg_zero] using at_neg h

theorem sp_small (h : Simple B) (hx : At R x 0) : sp R B x = 0 :=
  (sp_at B hx).trans h.zero

theorem sp_small_inv (h : Simple B) (hx : At R x⁻¹ 0) (hn : x ≠ 0) :
    sp R B x = 0 := (sp_inv h R x hn).symm.trans (sp_small h hx)

theorem sp_one (B : k → V) (hx : At R x 1) : sp R B x = sp R B 1 :=
  (sp_at B hx).trans (sp_at B (at_one R)).symm

theorem without_unit (B : k → V) (hx : At R x 1) (y : F) :
    sp R B (y/x) = sp R B y := by
  rw [div_eq_mul_inv,mul_comm]
  exact same B (by simpa only [inv_one] using at_inv hx one_ne_zero) y

theorem triangle (h : Simple B) (R : Place F k) (hc : c.p+c.q = 1) :
    sp R B c.x + sp R B c.p + sp R B c.q = sp R B 1 := by
  have hm : 1 - c.p = c.q := (eq_sub_of_add_eq' hc).symm
  have hn : c.p ≠ 1 := fun e => c.hq (hm.symm.trans (by rw [e,sub_self]))
  have he : 1 - 1/c.p = c.x⁻¹ := by
    rw [Point.x,inv_div,← hm]
    have := c.hp
    field_simp
    ring
  have hh := sp_three h R _ c.hp hn
  rw [hm,he,sp_inv h R _ (x_ne _)] at hh
  rw [← hh]
  abel

end

/- Cancellation of both cross partitions in the mixed chart. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {x y z : F} {a b c d : Point F} {B : k → V} {s t : k}

theorem first_primary (h : Simple B) (ha : At R a.p 0)
    (hu : At R a.q 1) (hc : c.p+c.q = 1) :
    sp R B (a.p*c.p/(a.q*c.q)) = sp R B (a.e c) := by
  by_cases hh : At R c.q 0
  · have hf := at_one_div (complement_p hc hh) hu
    rw [← same B hf (a.e c)]
    unfold Point.e
    rw [div_mul_div_comm,mul_comm c.p a.p]
  · have hq := at_small_div ha (inv_ok hh)
    have ht := at_small ha ((R.mul (live_inv (live_at hu one_ne_zero)).1 (shift_ok hc hh)).1)
    have he : a.p*c.p/(a.q*c.q) = a.p*(a.q⁻¹*(c.p/c.q)) := by
      simp only [div_eq_mul_inv,mul_inv]
      ring
    rw [he,sp_small h ht,Point.e,sp_small h hq]

theorem other_fraction (h : Shape a b c d) :
    a.p*c.p/(b.q*d.q) = (a.q*c.q)/(b.p*d.p) := by
  have hh := b.hq
  have hd := d.hq
  have hv := b.hp
  have ht := d.hp
  field_simp
  linear_combination product h

theorem cross_split (h : Simple B) (hf : Shape a b c d)
    (ha : At R a.p 0) (hu : At R a.q 1) (hb : At R b.p 1) (hc : c.p+c.q = 1) :
    splitTerm (sp R B) a c b d = sp R B (a.e c) + sp R B (d.e c) := by
  rw [splitTerm,first_primary h ha hu hc,other_fraction hf,← sp_inv h R _ (e_ne d c)]
  have he : a.q*c.q/(b.p*d.p) = a.q/b.p * (d.e c)⁻¹ := by
    rw [Point.e,inv_div,div_mul_div_comm]
  rw [he,same B (at_one_div hu hb)]

theorem pair_formula (h : Shape a b c d) :
    a.p*b.p/(c.q*d.q) = (a.q*b.q)/(c.p*d.p) := other_fraction (middle h)

end

/- The final mixed partition. Allow either or both remaining denominators to have positive order. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {x y z : F} {a b c d : Point F} {B : k → V} {s t : k}

theorem pair_loose (h : Simple B) (hf : Shape a b c d)
    (hu : At R a.q 1) (hb : At R b.q 0) (hn : At R c.p 1) :
    sp R B (a.p*b.p/(c.q*d.q)) = sp R B (c.e b) + sp R B (d.e b) := by
  have he : a.q*b.q/(c.p*d.p) = a.q/c.p * (d.e b)⁻¹ := by
    rw [Point.e,inv_div,div_mul_div_comm]
  have hx : sp R B (c.e b) = 0 := by
    apply sp_small_inv h _ (e_ne _ _)
    rw [Point.e,inv_div]
    exact at_small_div hb (live_inv (live_at hn one_ne_zero)).1
  rw [pair_formula hf,he,same B (at_one_div hu hn),sp_inv h R _ (e_ne d b),hx,zero_add]

theorem vanish_ratio (h : Simple B) (hf : Shape a b c d)
    (ha : At R a.p 0) (hu : At R a.q 1) (hb : At R b.p 1)
    (hc : ¬ At R c.q 0) (hd : ¬ At R d.q 0) (hd' : d.p+d.q = 1) :
    sp R B (c.e b) = 0 := by
  apply sp_small_inv h _ (e_ne _ _)
  have he : (c.e b)⁻¹ = (a.p*b.p/(c.q*d.q)) * (d.p/a.q) := by
    rw [pair_formula hf,Point.e,inv_div]
    have := a.hq
    have := c.hp
    have := d.hp
    field_simp
  have hu' := live_inv (live_at hu one_ne_zero)
  rw [he,show a.p*b.p/(c.q*d.q)*(d.p/a.q) = a.p*(b.p*a.q⁻¹*c.q⁻¹*(d.p/d.q)) from by
    simp only [div_eq_mul_inv,mul_inv]; ring]
  exact at_small ha (R.mul (R.mul (R.mul hb.1 hu'.1).1 (inv_ok hc)).1 (shift_ok hd' hd)).1

theorem pair_total (h : Simple B) (hf : Shape a b c d)
    (ha : At R a.p 0) (hu : At R a.q 1) (hb : At R b.p 1) (hv : At R b.q 0)
    (hc : c.p+c.q = 1) (hd : d.p+d.q = 1) :
    splitTerm (sp R B) a b c d =
      sp R B (a.e b) + (sp R B (c.e b) + sp R B (d.e b)) := by
  have he : a.p*b.p/(a.q*b.q) = (b.p/a.q) * a.e b :=
    by rw [Point.e,div_mul_div_comm,mul_comm b.p]
  rw [splitTerm,he,same B (at_one_div hb hu)]
  congr 1
  by_cases hh : At R c.q 0
  · exact pair_loose h hf hu hv (complement_p hc hh)
  by_cases hi : At R d.q 0
  · rw [mul_comm c.q d.q,add_comm]
    exact pair_loose h (last hf) hu hv (complement_p hd hi)
  have ht := at_small_div (at_small ha hb.1)
    (by rw [mul_inv];exact (R.mul (inv_ok hh) (inv_ok hi)).1 : R.ok (c.q*d.q)⁻¹)
  rw [sp_small h ht,vanish_ratio h hf ha hu hb hh hi hd,
    vanish_ratio h (last hf) ha hu hb hi hh hc,add_zero]

end

/- If two of the four diagonal arguments reduce to zero and infinity, only inversion and two triangle identities remain. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {x y z : F} {a b c d : Point F} {B : k → V} {s t : k}

theorem middle_links (h : Simple B) (hu : At R a.q 1) (hb : At R b.p 1)
    (hc : c.p+c.q = 1) :
    sp R B c.x + sp R B (c.e a) + sp R B (b.e c) = sp R B 1 := by
  have he : b.e c = b.p*c.q⁻¹ := div_eq_mul_inv _ _
  rw [show c.e a = c.p/a.q from rfl,without_unit B hu,he,same B hb,sp_inv h R c.q c.hq]
  exact triangle h R hc

theorem mixed_identity (h : Simple B) (hf : Shape a b c d)
    (ht : a.p+a.q = 1) (ha : At R a.p 0) (hv : At R b.q 0) :
    Identity (sp R B) a b c d := by
  have hu := complement_q ht ha
  have ht' := hf.ab.symm.trans ht
  have hb := complement_p ht' hv
  have hc := hf.bc.symm.trans ht'
  have hd := hf.cd.symm.trans hc
  have he : sp R B a.x = 0 :=
    sp_small h (at_small_div (at_neg_zero ha) (live_inv (live_at hu one_ne_zero)).1)
  have he' : sp R B b.x = 0 := by
    refine sp_small_inv h ?_ (x_ne b)
    rw [Point.x,inv_div]
    exact at_small_div hv (live_inv (live_neg (live_at hb one_ne_zero))).1
  have hx : sp R B (b.e a) = sp R B 1 := sp_one B (at_one_div hb hu)
  rw [Identity,lhs,rhs,pair_total h hf ha hu hb hv hc hd,
    cross_split h hf ha hu hb hc,cross_split h (last hf) ha hu hb hd]
  rw [link,link,link,link,link,link,he,he',hx]
  have h1 := middle_links h hu hb hc
  have h2 := middle_links h hu hb hd
  rw [show sp R B c.x = sp R B 1 - sp R B (b.e c) - sp R B (c.e a) from
    eq_sub_of_add_eq (eq_sub_of_add_eq h1),
    show sp R B d.x = sp R B 1 - sp R B (b.e d) - sp R B (d.e a) from
    eq_sub_of_add_eq (eq_sub_of_add_eq h2)]
  abel

theorem to_small (hx : At R a.x 0) : At R (a.p/(a.p+a.q)) 0 ∧ a.p+a.q ≠ 0 := by
  have hh : At R ((a.p+a.q)/a.q) 1 := by
    have he : (a.p+a.q)/a.q = 1-a.x := by
      unfold Point.x
      rw [add_div,div_self a.hq,neg_div,sub_neg_eq_add,add_comm]
    rw [he]
    exact one_minus hx
  have hn : a.p+a.q ≠ 0 := by
    intro he
    have ht := hh.2
    rw [he,zero_div,R.zero.2] at ht
    exact zero_ne_one ht
  refine ⟨?_,hn⟩
  have hq := a.hq
  have hu := at_small_div (at_neg_zero hx) (live_inv (live_at hh one_ne_zero)).1
  rw [show a.p/(a.p+a.q) = (-a.x) / ((a.p+a.q)/a.q) from by
    simp only [Point.x,neg_div,neg_neg,div_div_div_cancel_right₀ hq]]
  exact hu

theorem mixed (h : Simple B) (hf : Shape a b c d)
    (ha : At R a.x 0) (hb : At R b.x⁻¹ 0) : Identity (sp R B) a b c d := by
  obtain ⟨hx,ht⟩ := to_small ha
  let e : Point F := ⟨b.q,b.p,b.hq,b.hp⟩
  have hu : e.x = b.x⁻¹ := by simp only [Point.x,e,inv_div,neg_div,inv_neg]
  have hv := (to_small (a := e) (by rwa [hu] : At R e.x 0)).1
  dsimp only [e] at hv
  rw [add_comm b.q,← hf.ab] at hv
  exact (scaled_id _ ht).mp (mixed_identity h (scaled_shape hf ht)
    (by dsimp only [rescale];rw [← add_div,div_self ht]) hx hv)

end

#print axioms at_one_div
#print axioms at_one_mul
#print axioms inv_ok
#print axioms complement_p
#print axioms complement_q
#print axioms shift_ok
#print axioms at_neg_zero
#print axioms sp_small
#print axioms sp_small_inv
#print axioms sp_one
#print axioms without_unit
#print axioms triangle
#print axioms first_primary
#print axioms other_fraction
#print axioms cross_split
#print axioms pair_formula
#print axioms pair_loose
#print axioms vanish_ratio
#print axioms pair_total
#print axioms middle_links
#print axioms mixed_identity
#print axioms to_small
#print axioms mixed

end WeightProof.Trilog

import TrilogMinimum

/-!
The remaining branch and the specialization theorem for the cyclic identity.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace WeightProof.Trilog

/- The integral model with all eight coordinates invertible reduces without dropping terms. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {x y z : F} {a b c d : Point F} {B : k → V} {s t : k}

def Good (R : Place F k) (a : Point F) := Live R a.p ∧ Live R a.q

def reduce (ha : Good R a) : Point k := ⟨R.r a.p,R.r a.q,ha.1.2,ha.2.2⟩

theorem reduce_shape (hf : Shape a b c d)
    (ha : Good R a) (hb : Good R b) (hc : Good R c) (hd : Good R d) :
    Shape (reduce ha) (reduce hb) (reduce hc) (reduce hd) := by
  constructor
  · exact (R.add ha.1.1 ha.2.1).2.symm.trans
      ((congrArg R.r hf.ab).trans (R.add hb.1.1 hb.2.1).2)
  · exact (R.add hb.1.1 hb.2.1).2.symm.trans
      ((congrArg R.r hf.bc).trans (R.add hc.1.1 hc.2.1).2)
  · exact (R.add hc.1.1 hc.2.1).2.symm.trans
      ((congrArg R.r hf.cd).trans (R.add hd.1.1 hd.2.1).2)
  · have u := at_def ha.1.1
    have v := at_def hb.1.1
    have w := at_def hc.1.1
    have e := at_def hb.2.1
    have f := at_def hc.2.1
    have g := at_def hd.2.1
    have hh := at_sub (at_add (at_sub (at_mul (at_mul e f) g)
      (at_mul (at_mul u f) g)) (at_mul (at_mul u v) g)) (at_mul (at_mul u v) w)
    rw [hf.cubic] at hh
    exact hh.2.symm.trans R.zero.2

theorem reduce_x (B : k → V) (ha : Good R a) :
    sp R B a.x = B (reduce ha).x :=
  sp_at B (at_div (at_neg (at_def ha.1.1)) (at_def ha.2.1) ha.2.2)

theorem reduce_link (B : k → V) (ha : Good R a) (hb : Good R b) :
    link (sp R B) a b = link B (reduce ha) (reduce hb) :=
  congrArg₂ (· + ·) (sp_at B (at_div (at_def ha.1.1) (at_def hb.2.1) hb.2.2))
    (sp_at B (at_div (at_def hb.1.1) (at_def ha.2.1) ha.2.2))

theorem reduce_split (B : k → V) (ha : Good R a) (hb : Good R b)
    (hc : Good R c) (hd : Good R d) :
    splitTerm (sp R B) a b c d = splitTerm B (reduce ha) (reduce hb) (reduce hc) (reduce hd) := by
  have he := at_mul (at_def ha.1.1) (at_def hb.1.1)
  exact congrArg₂ (· + ·) (sp_at B (at_div he (at_mul (at_def ha.2.1) (at_def hb.2.1))
    (mul_ne_zero ha.2.2 hb.2.2))) (sp_at B (at_div he (at_mul (at_def hc.2.1)
      (at_def hd.2.1)) (mul_ne_zero hc.2.2 hd.2.2)))

theorem good_identity (hr : R4 B) (hf : Shape a b c d)
    (ha : Good R a) (hb : Good R b) (hc : Good R c) (hd : Good R d) :
    Identity (sp R B) a b c d := by
  rw [Identity,lhs,rhs,reduce_x B ha,reduce_x B hb,reduce_x B hc,reduce_x B hd,
    reduce_link B ha hb,reduce_link B ha hc,reduce_link B ha hd,reduce_link B hb hc,
    reduce_link B hb hd,reduce_link B hc hd,reduce_split B ha hb hc hd,
    reduce_split B ha hc hb hd,reduce_split B ha hd hb hc,sp_at B (at_one R)]
  exact hr _ _ _ _ (reduce_shape hf ha hb hc hd)

end

/- Specialization of the homogeneous relation and of the cyclic 22-term relation. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {x y z : F} {a b c d : Point F} {B : k → V} {s t : k}

theorem good_scaled (ha : Live R a.x) (hab : Below R a b) (hba : Below R b a) :
    Good R (rescale b.q b.hq a) := by
  refine ⟨?_,parallel hab hba⟩
  have he := live_mul (parallel hab hba) (live_neg ha)
  rw [← edge_factor] at he
  exact he

theorem minimum_four (h : Bad R B a b c d) (hr : R4 B) (hab : Below R a b)
    (hbc : Below R b c) (hcd : Below R c d) (hda : Below R d a) : False := by
  have haa := below_trans (below_trans (below_trans hab hbc) hcd) hda
  have ha := diagonal h
  have hb := diagonal (bad_first h)
  have hc := diagonal (bad_first (bad_middle h))
  have hd := diagonal (bad_first (bad_middle (bad_last h)))
  apply h.fails
  apply (scaled_id _ a.hq).mp
  exact good_identity hr (scaled_shape h.shape a.hq)
    (good_scaled ha haa haa) (good_scaled hb (below_trans hbc (below_trans hcd hda)) hab)
    (good_scaled hc (below_trans hcd hda) (below_trans hab hbc))
    (good_scaled hd hda (below_trans hab (below_trans hbc hcd)))

theorem all_orders (h : SortedFailure R B) (hr : R4 B) : False := by
  obtain ⟨a,b,c,d,hf,hab,hbc,hcd⟩ := h
  have hba := first_pair hf hab hbc hcd
  by_cases hcb : Below R c b
  · have hca := below_trans hcb hba
    by_cases hdc : Below R d c
    · exact minimum_four hf hr hab hbc hcd (below_trans hdc hca)
    · exact minimum_three hf hab hbc hca (narrow hcd hdc)
  · exact minimum_pair hf hab (narrow hbc hcb) hcd

theorem sp_homogeneous (R : Place F k) (h : Simple B) (hr : R4 B) : R4 (sp R B) := by
  intro a b c d hf
  by_contra hn
  exact all_orders (sort_failure (show Bad R B a b c d from ⟨h,hf,hn⟩)) hr

theorem sp22 (R : Place F k) (h : Simple B) (hr : R22 B) : R22 (sp R B) :=
  cyclic_of_homogeneous (sp_inv h R) (sp_homogeneous R h (homogeneous h.inv hr))

end

#print axioms reduce_shape
#print axioms reduce_x
#print axioms reduce_link
#print axioms reduce_split
#print axioms good_identity
#print axioms good_scaled
#print axioms minimum_four
#print axioms all_orders
#print axioms sp_homogeneous
#print axioms sp22

end WeightProof.Trilog

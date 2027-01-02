import TrilogOrderCases

/-!
Two or three minimal denominators. Each branch uses only the elementary identities on residues.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace WeightProof.Trilog

/- At a two-slot minimum the near edge is one and both distant edges are retained exactly. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {x y z : F} {a b c d : Point F} {B : k → V} {s t : k}

theorem split_edges (C : F → V) (a b c d : Point F) :
    splitTerm C a b c d = C (a.x*b.x) + C (a.e c * b.e d) := by
  simp only [splitTerm,Point.e,Point.x,div_mul_div_comm,neg_mul_neg]

theorem near_distant (B : k → V) (hab : At R (a.e b) 1) (hc : At R c.x 1)
    (d : Point F) : splitTerm (sp R B) a c b d = sp R B a.x + sp R B (c.e d) := by
  rw [split_edges,mul_comm a.x,same B hc,same B hab]

theorem fixed_pair (hf : Shape a b c d) (hc : At R c.x 1) (hd : At R d.x 1) :
    At R (a.x*b.x) 1 := by
  have he : a.x*b.x = (c.x*d.x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← mul_assoc,cross hf]
  rw [he]
  simpa only [inv_one] using at_inv (at_one_mul hc hd) one_ne_zero

theorem fixed_inv (h : Simple B) (ha : At R (x*y) 1) (hy : y ≠ 0) :
    sp R B x = sp R B y := by
  calc
    _ = sp R B ((x*y)*y⁻¹) := by rw [mul_inv_cancel_right₀ hy]
    _ = _ := (same B ha y⁻¹).trans (sp_inv h R y hy)

theorem minimum_pair (h : Bad R B a b c d)
    (hab : Below R a b) (hbc : Drop R b c) (hcd : Below R c d) : False := by
  have hba := first_pair h hab hbc.1 hcd
  have hac := drop_left hab hbc
  have had := drop_right hac hcd
  have hbd := drop_right hbc hcd
  have ha := diagonal h
  have hb := diagonal (bad_first h)
  have hc := diagonal (bad_first (bad_middle h))
  have hd := diagonal (bad_first (bad_middle (bad_last h)))
  have he := first_edge_one h hab hbc hcd
  have he' := first_edge_one (bad_first h) hba hac hcd
  have hu := later_one hb h.shape.bc hbc
  have hv := later_one hb (h.shape.bc.trans h.shape.cd) hbd
  have hp := fixed_pair h.shape hu hv
  have hs := h.simple
  apply h.fails
  rw [Identity,lhs,rhs,near_distant B he hu,near_distant B he hv,split_edges,
    sp_one B hp,sp_small hs (at_small (edge_zero ha hac) (edge_zero hb hbd).1),
    link_vanish hs ha hc hac,link_vanish hs ha hd had,link_vanish hs hb hc hbc,
    link_vanish hs hb hd hbd,sp_one B hu,sp_one B hv,link,link,
    sp_one B he,sp_one B he',fixed_inv hs hp (x_ne b)]
  abel

end

/- The two orientations of a three-slot minimum give ordinary three-term identities. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {x y z : F} {a b c d : Point F} {B : k → V} {s t : k}

theorem cycle_three (h : Simple B) {u v w : k} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : 1-u+u*v = 0) (hf : 1-v+v*w = 0) : B u + B v + B w = B 1 := by
  have hn : u ≠ 1 := by
    intro hy
    rw [hy,sub_self,one_mul,zero_add] at he
    exact hv he
  have hm := sub_ne_zero.mpr (Ne.symm hn)
  have hy : v = 1-1/u := by
    field_simp
    linear_combination he
  have hz : w = (1-u)⁻¹ := by
    field_simp
    linear_combination (w-1)*he - u*hf
  rw [hy,hz,h.inv _ hm,add_right_comm,h.three _ hu hn]

theorem path_three (h : Bad R B a b c d)
    (hab : Below R a b) (hbc : Below R b c) (hcd : Drop R c d) :
    1 - R.r (a.e b) + R.r (a.e b)*R.r (b.e c) = 0 := by
  have he := residue_path h hab hbc hcd.1
  rw [(edge_zero (diagonal (bad_first (bad_middle h))) hcd).2,mul_zero,sub_zero] at he
  exact he

theorem sum_three (h : Bad R B a b c d)
    (hab : Below R a b) (hbc : Below R b c) (hca : Below R c a) (hcd : Drop R c d) :
    sp R B (a.e b) + sp R B (b.e c) + sp R B (c.e a) = sp R B 1 := by
  have ha := edge_live (diagonal h) hab (below_trans hbc hca)
  have hb := edge_live (diagonal (bad_first h)) hbc (below_trans hca hab)
  have hc := edge_ok (diagonal (bad_first (bad_middle h))) hca
  have he := path_three h hab hbc hcd
  have hf := path_three (bad_middle (bad_first h)) hbc hca (drop_left (below_trans hab hbc) hcd)
  rw [sp_at B (at_def ha.1),sp_at B (at_def hb.1),sp_at B (at_def hc),sp_at B (at_one R)]
  exact cycle_three h.simple ha.2 hb.2 he hf

theorem link_three (h : Bad R B a b c d)
    (hab : Below R a b) (hbc : Below R b c) (hca : Below R c a) (hcd : Drop R c d) :
    link (sp R B) a b + link (sp R B) a c + link (sp R B) b c =
      sp R B 1 + sp R B 1 := by
  have h1 := sum_three h hab hbc hca hcd
  have h2 := sum_three (bad_first h) (below_trans hbc hca)
    (below_trans hab hbc) (below_trans hca hab) hcd
  conv_rhs => lhs;rw [← h1]
  conv_rhs => rhs;rw [← h2]
  unfold link
  abel

end

/- The other three partitions at a three-slot minimum reproduce the three near diagonals. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {x y z : F} {a b c d : Point F} {B : k → V} {s t : k}

theorem distant_partition (h : Bad R B a b c d)
    (hac : Below R a c) (hbd : Drop R b d) (hd : At R d.x 1) :
    splitTerm (sp R B) a b c d = sp R B c.x := by
  have he := edge_ok (diagonal h) hac
  have hf := edge_zero (diagonal (bad_first h)) hbd
  have hv : a.x*b.x = (d.x*c.x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← mul_assoc,cross (last h.shape)]
  rw [split_edges,mul_comm (a.e c),sp_small h.simple (at_small hf he),add_zero,
    hv,sp_inv h.simple R _ (mul_ne_zero (x_ne d) (x_ne c)),same B hd]

theorem minimum_three (h : Bad R B a b c d)
    (hab : Below R a b) (hbc : Below R b c) (hca : Below R c a) (hcd : Drop R c d) :
    False := by
  have hac := below_trans hab hbc
  have had := drop_left hac hcd
  have hbd := drop_left hbc hcd
  have ha := diagonal h
  have hb := diagonal (bad_first h)
  have hc := diagonal (bad_first (bad_middle h))
  have hd := diagonal (bad_first (bad_middle (bad_last h)))
  have he := later_one hc h.shape.cd hcd
  have hs := h.simple
  have ht := bad_middle (bad_first h)
  apply h.fails
  rw [Identity,lhs,rhs,distant_partition h hac hbd he,
    distant_partition (bad_middle h) hab hcd he,
    complement (middle (last h.shape)) (sp_inv hs R),
    distant_partition ht (below_trans hbc hca) hcd he,
    link_vanish hs ha hd had,link_vanish hs hb hd hbd,link_vanish hs hc hd hcd,
    sp_one B he]
  have hw := link_three h hab hbc hca hcd
  rw [show link (sp R B) a b =
    sp R B 1 + sp R B 1 - link (sp R B) b c - link (sp R B) a c from
    eq_sub_of_add_eq (eq_sub_of_add_eq hw)]
  abel

end

#print axioms split_edges
#print axioms near_distant
#print axioms fixed_pair
#print axioms fixed_inv
#print axioms minimum_pair
#print axioms cycle_three
#print axioms path_three
#print axioms sum_three
#print axioms link_three
#print axioms distant_partition
#print axioms minimum_three

end WeightProof.Trilog

import TrilogPoles

/-!
In any failure the diagonals are units. Order the denominators and reduce the cubic.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace WeightProof.Trilog

/- A failure would have to consist entirely of units on the diagonal. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {x y z : F} {a b c d : Point F} {B : k → V} {s t : k}

structure Bad (R : Place F k) (B : k → V) (a b c d : Point F) : Prop where
  simple : Simple B
  shape : Shape a b c d
  fails : ¬ Identity (sp R B) a b c d

theorem bad_first (h : Bad R B a b c d) : Bad R B b a c d :=
  ⟨h.simple,first h.shape,fun he => h.fails ((switch_first h.shape (sp_inv h.simple R)).mp he)⟩

theorem bad_middle (h : Bad R B a b c d) : Bad R B a c b d :=
  ⟨h.simple,middle h.shape,fun he => h.fails (switch_middle.mp he)⟩

theorem bad_last (h : Bad R B a b c d) : Bad R B a b d c :=
  ⟨h.simple,last h.shape,fun he => h.fails (switch_last.mp he)⟩

theorem next_ok (h : Bad R B a b c d) (ha : At R a.x 0) : R.ok b.x := by
  have hn : ¬ At R b.x⁻¹ 0 := fun hb => h.fails (mixed h.simple h.shape ha hb)
  simpa only [inv_inv] using inv_ok hn

theorem not_small (h : Bad R B a b c d) : ¬ At R a.x 0 := by
  intro ha
  have hb := next_ok h ha
  have hc := next_ok (bad_middle h) ha
  have hd := next_ok (bad_middle (bad_last h)) ha
  have he := at_small (at_small (at_small ha hb) hc) hd
  rw [cross h.shape] at he
  exact one_ne_zero (R.one.2.symm.trans he.2)

theorem diagonal (h : Bad R B a b c d) : Live R a.x := by
  have hb := inv_ok (not_small (bad_first h))
  have hc := inv_ok (not_small (bad_first (bad_middle h)))
  have hd := inv_ok (not_small (bad_first (bad_middle (bad_last h))))
  have he : a.x = b.x⁻¹ * c.x⁻¹ * d.x⁻¹ := by
    have hu := x_ne b
    have hv := x_ne c
    have hw := x_ne d
    field_simp
    exact cross h.shape
  refine live_both (x_ne a) ?_ (inv_ok (not_small h))
  rw [he]
  exact (R.mul (R.mul hb hc).1 hd).1

end

/- Sort four slots by valuation using only comparison of pairs. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {x y z : F} {a b c d : Point F} {B : k → V} {s t : k}

def Below (R : Place F k) (a b : Point F) := R.ok (a.q/b.q)

theorem comparable (R : Place F k) (a b : Point F) : Below R a b ∨ Below R b a := by
  simpa only [Below,inv_div] using R.total (a.q/b.q)

theorem below_trans (h : Below R a b) (h' : Below R b c) : Below R a c := by
  unfold Below at *
  simpa only [div_mul_div_cancel₀ b.hq] using (R.mul h h').1

theorem parallel (h : Below R a b) (h' : Below R b a) : Live R (a.q/b.q) :=
  live_both (div_ne_zero a.hq b.hq) h (by rw [inv_div]; exact h')

theorem narrow (h : Below R a b) (h' : ¬ Below R b a) : At R (a.q/b.q) 0 := by
  refine ⟨h,Classical.byContradiction ?_⟩
  intro hn
  have hh := (R.inv h hn).1
  rw [inv_div] at hh
  exact h' hh

def SortedFailure (R : Place F k) (B : k → V) :=
  ∃ a b c d, Bad R B a b c d ∧ Below R a b ∧ Below R b c ∧ Below R c d

theorem insert_fourth (h : Bad R B a b c d) (hab : Below R a b) (hbc : Below R b c) :
    SortedFailure R B := by
  rcases comparable R c d with hcd | hdc
  · exact ⟨_,_,_,_,h,hab,hbc,hcd⟩
  rcases comparable R b d with hbd | hdb
  · exact ⟨_,_,_,_,bad_last h,hab,hbd,hdc⟩
  rcases comparable R a d with had | hda
  · exact ⟨_,_,_,_,bad_middle (bad_last h),had,hdb,hbc⟩
  · exact ⟨_,_,_,_,bad_first (bad_middle (bad_last h)),hda,hab,hbc⟩

theorem insert_third (h : Bad R B a b c d) (hab : Below R a b) : SortedFailure R B := by
  rcases comparable R b c with hbc | hcb
  · exact insert_fourth h hab hbc
  rcases comparable R a c with hac | hca
  · exact insert_fourth (bad_middle h) hac hcb
  · exact insert_fourth (bad_first (bad_middle h)) hca hab

theorem sort_failure (h : Bad R B a b c d) : SortedFailure R B := by
  rcases comparable R a b with hab | hba
  · exact insert_third h hab
  · exact insert_third (bad_first h) hba

end

/- A strict drop annuls both oriented edges, and the later diagonal specializes to one. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {x y z : F} {a b c d : Point F} {B : k → V} {s t : k}

def Drop (R : Place F k) (a b : Point F) := At R (a.q/b.q) 0

theorem drop_left (h : Below R a b) (h' : Drop R b c) : Drop R a c := by
  simpa only [Drop,mul_comm (b.q/c.q),div_mul_div_cancel₀ b.hq] using at_small h' h

theorem drop_right (h : Drop R a b) (h' : Below R b c) : Drop R a c := by
  simpa only [Drop,div_mul_div_cancel₀ b.hq] using at_small h h'

theorem edge_factor (a b : Point F) : a.e b = a.q/b.q * (-a.x) := by
  simp only [Point.e,Point.x,neg_div,neg_neg]
  rw [mul_comm,div_mul_div_cancel₀ a.hq]

theorem edge_ok (ha : Live R a.x) (h : Below R a b) : R.ok (a.e b) := by
  rw [edge_factor]
  exact (R.mul h (live_neg ha).1).1

theorem edge_live (ha : Live R a.x) (h : Below R a b) (h' : Below R b a) :
    Live R (a.e b) := by
  rw [edge_factor]
  exact live_mul (parallel h h') (live_neg ha)

theorem edge_zero (ha : Live R a.x) (h : Drop R a b) : At R (a.e b) 0 := by
  rw [edge_factor]
  exact at_small h (live_neg ha).1

theorem edge_pole (hb : Live R b.x) (h : Drop R a b) : At R (b.e a)⁻¹ 0 := by
  rw [edge_factor,mul_inv,inv_div]
  exact at_small h (live_inv (live_neg hb)).1

theorem link_vanish (hs : Simple B) (ha : Live R a.x) (hb : Live R b.x)
    (h : Drop R a b) : link (sp R B) a b = 0 := by
  rw [link,sp_small hs (edge_zero ha h),sp_small_inv hs (edge_pole hb h) (e_ne b a),add_zero]

theorem later_one (ha : Live R a.x) (hab : a.p+a.q = b.p+b.q) (h : Drop R a b) :
    At R b.x 1 := by
  have he : b.x = 1 - (a.q/b.q)*(1-a.x) := by
    have hu := a.hq
    have hv := b.hq
    unfold Point.x
    field_simp
    linear_combination hab
  rw [he]
  exact one_minus (at_small h (at_sub (at_one R) (at_def ha.1)).1)

end

/- The cubic relation along an ordered path, reduced before any further division. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {x y z : F} {a b c d : Point F} {B : k → V} {s t : k}

theorem edge_path (h : Shape a b c d) :
    1 - a.e b + (a.e b)*(b.e c) - (a.e b)*(b.e c)*(c.e d) = 0 := by
  have hb := b.hq
  have hc := c.hq
  have hd := d.hq
  unfold Point.e
  field_simp
  linear_combination h.cubic

theorem residue_path (h : Bad R B a b c d)
    (hab : Below R a b) (hbc : Below R b c) (hcd : Below R c d) :
    1 - R.r (a.e b) + R.r (a.e b)*R.r (b.e c)
      - R.r (a.e b)*R.r (b.e c)*R.r (c.e d) = 0 := by
  have h1 := at_def (edge_ok (diagonal h) hab)
  have h2 := at_def (edge_ok (diagonal (bad_first h)) hbc)
  have h3 := at_def (edge_ok (diagonal (bad_first (bad_middle h))) hcd)
  have he := at_sub (at_add (at_sub (at_one R) h1) (at_mul h1 h2)) (at_mul (at_mul h1 h2) h3)
  rw [edge_path h.shape] at he
  exact he.2.symm.trans R.zero.2

theorem first_pair (h : Bad R B a b c d)
    (hab : Below R a b) (hbc : Below R b c) (hcd : Below R c d) : Below R b a := by
  by_contra hn
  have he := residue_path h hab hbc hcd
  rw [(edge_zero (diagonal h) (narrow hab hn)).2] at he
  simp at he

theorem first_edge_one (h : Bad R B a b c d)
    (hab : Below R a b) (hbc : Drop R b c) (hcd : Below R c d) : At R (a.e b) 1 := by
  have he := residue_path h hab hbc.1 hcd
  rw [(edge_zero (diagonal (bad_first h)) hbc).2,mul_zero,zero_mul,add_zero,sub_zero] at he
  exact ⟨edge_ok (diagonal h) hab,(sub_eq_zero.mp he).symm⟩

end

#print axioms bad_first
#print axioms bad_middle
#print axioms bad_last
#print axioms next_ok
#print axioms not_small
#print axioms diagonal
#print axioms comparable
#print axioms below_trans
#print axioms parallel
#print axioms narrow
#print axioms insert_fourth
#print axioms insert_third
#print axioms sort_failure
#print axioms drop_left
#print axioms drop_right
#print axioms edge_factor
#print axioms edge_ok
#print axioms edge_live
#print axioms edge_zero
#print axioms edge_pole
#print axioms link_vanish
#print axioms later_one
#print axioms edge_path
#print axioms residue_path
#print axioms first_pair
#print axioms first_edge_one

end WeightProof.Trilog

import TrilogCoordinates

/-!
Specialization, elementary identities and simultaneous scaling.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace WeightProof.Trilog

/- Elementary calculus of residues at a place. Values outside the valuation ring are irrelevant. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

structure Place (F k : Type) [Field F] [Field k] where
  ok : F → Prop
  r : F → k
  total : ∀ x, ok x ∨ ok x⁻¹
  zero : ok 0 ∧ r 0 = 0
  one : ok 1 ∧ r 1 = 1
  add : ∀ {x y}, ok x → ok y → ok (x+y) ∧ r (x+y) = r x + r y
  neg : ∀ {x}, ok x → ok (-x) ∧ r (-x) = -r x
  mul : ∀ {x y}, ok x → ok y → ok (x*y) ∧ r (x*y) = r x*r y
  inv : ∀ {x}, ok x → r x ≠ 0 → ok x⁻¹ ∧ r x⁻¹ = (r x)⁻¹

def At (R : Place F k) (x : F) (s : k) := R.ok x ∧ R.r x = s

def Live (R : Place F k) (x : F) := R.ok x ∧ R.r x ≠ 0

def sp (R : Place F k) (B : k → V) (x : F) : V := if R.ok x then B (R.r x) else 0

variable {R : Place F k} {x y z : F} {a b c d : Point F} {B : k → V} {s t : k}

theorem at_zero (R : Place F k) : At R 0 0 := R.zero

theorem at_one (R : Place F k) : At R 1 1 := R.one

theorem at_mul (h : At R x s) (h' : At R y t) : At R (x*y) (s*t) :=
  ⟨(R.mul h.1 h'.1).1,by rw [(R.mul h.1 h'.1).2,h.2,h'.2]⟩

theorem at_add (h : At R x s) (h' : At R y t) : At R (x+y) (s+t) :=
  ⟨(R.add h.1 h'.1).1,by rw [(R.add h.1 h'.1).2,h.2,h'.2]⟩

theorem at_neg (h : At R x s) : At R (-x) (-s) := ⟨(R.neg h.1).1,by rw [(R.neg h.1).2,h.2]⟩

theorem at_sub (h : At R x s) (h' : At R y t) : At R (x-y) (s-t) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact at_add h (at_neg h')

theorem at_inv (h : At R x s) (hs : s ≠ 0) : At R x⁻¹ s⁻¹ := by
  rw [← h.2] at hs ⊢
  exact R.inv h.1 hs

theorem at_div (h : At R x s) (h' : At R y t) (ht : t ≠ 0) : At R (x/y) (s/t) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact at_mul h (at_inv h' ht)

theorem at_def (h : R.ok x) : At R x (R.r x) := ⟨h,rfl⟩

theorem live_at (h : At R x s) (hs : s ≠ 0) : Live R x := ⟨h.1,h.2 ▸ hs⟩

theorem live_mul (h : Live R x) (h' : Live R y) : Live R (x*y) :=
  live_at (at_mul (at_def h.1) (at_def h'.1)) (mul_ne_zero h.2 h'.2)

theorem live_inv (h : Live R x) : Live R x⁻¹ :=
  live_at (at_inv (at_def h.1) h.2) (inv_ne_zero h.2)

theorem live_div (h : Live R x) (h' : Live R y) : Live R (x/y) :=
  live_at (at_div (at_def h.1) (at_def h'.1) h'.2) (div_ne_zero h.2 h'.2)

theorem live_neg (h : Live R x) : Live R (-x) :=
  live_at (at_neg (at_def h.1)) (neg_ne_zero.mpr h.2)

theorem live_both (hx : x ≠ 0) (h : R.ok x) (h' : R.ok x⁻¹) : Live R x := by
  refine ⟨h,fun he => ?_⟩
  have hh := (R.mul h h').2
  rw [mul_inv_cancel₀ hx,R.one.2,he,zero_mul] at hh
  exact one_ne_zero hh

theorem trichotomy (R : Place F k) (x : F) :
    At R x 0 ∨ Live R x ∨ At R x⁻¹ 0 := by
  by_cases h : R.ok x
  · by_cases he : R.r x = 0
    · exact .inl ⟨h,he⟩
    exact .inr (.inl ⟨h,he⟩)
  have he := (R.total x).resolve_left h
  refine .inr (.inr ⟨he,?_⟩)
  by_contra hn
  exact h (by simpa only [inv_inv] using (R.inv he hn).1)

theorem sp_at (B : k → V) (h : At R x s) : sp R B x = B s := by
  rw [sp,ite_eq_left h.1,h.2]

end

/- The zero and pole conventions for inversion and the three-term relation. Quotients with residue one act trivially on every symbol. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

def Three (B : F → V) : Prop :=
  ∀ x : F, x ≠ 0 → x ≠ 1 → B x + B (1-x) + B (1-1/x) = B 1

structure Simple (B : F → V) : Prop where
  zero : B 0 = 0
  inv : EvenInv B
  three : Three B

variable {R : Place F k} {x y z : F} {a b c d : Point F} {B : k → V} {s t : k}

theorem at_small (hx : At R x 0) (hy : R.ok y) : At R (x*y) 0 := by
  simpa only [zero_mul] using at_mul hx (at_def hy)

theorem at_small_div (hx : At R x 0) (hy : R.ok y⁻¹) : At R (x/y) 0 := by
  rw [div_eq_mul_inv]
  exact at_small hx hy

theorem small_inv (hx : At R x 0) (hn : x ≠ 0) : ¬ R.ok x⁻¹ :=
  fun h => (live_both hn hx.1 h).2 hx.2

theorem sp_inv (h : Simple B) (R : Place F k) : EvenInv (sp R B) := by
  intro x hx
  rcases trichotomy R x with hs | hs | hs
  · rw [sp_at B hs,h.zero,sp,ite_eq_right (small_inv hs hx)]
  · rw [sp_at B (at_inv (at_def hs.1) hs.2),sp_at B (at_def hs.1),h.inv _ hs.2]
  · have hh := small_inv hs (inv_ne_zero hx)
    rw [inv_inv] at hh
    rw [sp_at B hs,h.zero,sp,ite_eq_right hh]

theorem one_minus (h : At R x 0) : At R (1-x) 1 := by
  simpa only [sub_zero] using at_sub (at_one R) h

theorem poles (B : k → V) (hx : At R x⁻¹ 0) (hn : x ≠ 0) :
    sp R B x = 0 ∧ sp R B (1-x) = 0 := by
  have hh := small_inv hx (inv_ne_zero hn)
  rw [inv_inv] at hh
  have ht : ¬ R.ok (1-x) := by
    intro ht
    have hu := at_sub (at_one R) (at_def ht)
    rw [sub_sub_cancel] at hu
    exact hh hu.1
  exact ⟨by rw [sp,ite_eq_right hh],by rw [sp,ite_eq_right ht]⟩

theorem sp_three (h : Simple B) (R : Place F k) : Three (sp R B) := by
  intro x hx _
  rw [one_div]
  rcases trichotomy R x with hs | hs | hs
  · have hp := poles B (x := x⁻¹) (by rwa [inv_inv]) (inv_ne_zero hx)
    rw [sp_at B hs,h.zero,sp_at B (one_minus hs),hp.2,sp_at B (at_one R),zero_add,add_zero]
  · have hu := at_def hs.1
    rw [sp_at B hu,sp_at B (at_sub (at_one R) hu),
      sp_at B (at_sub (at_one R) (at_inv hu hs.2)),sp_at B (at_one R)]
    by_cases he : R.r x = 1
    · simp [he,h.zero]
    rw [← one_div]
    exact h.three _ hs.2 he
  · have hp := poles B hs hx
    rw [hp.1,hp.2,sp_at B (one_minus hs),sp_at B (at_one R),zero_add,zero_add]

theorem simple_specializes (h : Simple B) (R : Place F k) : Simple (sp R B) :=
  ⟨(sp_at B (at_zero R)).trans h.zero,sp_inv h R,sp_three h R⟩

theorem same (B : k → V) (ht : At R x 1) (y : F) : sp R B (x*y) = sp R B y := by
  by_cases hy : R.ok y
  · rw [sp_at B (at_mul ht (at_def hy)),one_mul,sp_at B (at_def hy)]
  have he : ¬ R.ok (x*y) := by
    intro he
    have hx : x ≠ 0 := fun h => one_ne_zero (ht.2.symm.trans (h ▸ R.zero.2))
    have hh := (R.mul (at_inv ht one_ne_zero).1 he).1
    rw [inv_mul_cancel_left₀ hx] at hh
    exact hy hh
  rw [sp,ite_eq_right he,sp,ite_eq_right hy]

end

/- Common scaling allows a unit sum in the mixed case and integral coordinates on the regular chart. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {a b c d : Point F} {B : F → V}

def rescale (t : F) (ht : t ≠ 0) (a : Point F) : Point F :=
  ⟨a.p/t,a.q/t,div_ne_zero a.hp ht,div_ne_zero a.hq ht⟩

theorem scaled_shape (h : Shape a b c d) {t : F} (ht : t ≠ 0) :
    Shape (rescale t ht a) (rescale t ht b) (rescale t ht c) (rescale t ht d) := by
  constructor
  · dsimp [rescale]; rw [← add_div,← add_div,h.ab]
  · dsimp [rescale]; rw [← add_div,← add_div,h.bc]
  · dsimp [rescale]; rw [← add_div,← add_div,h.cd]
  · dsimp [rescale]
    field_simp
    linear_combination h.cubic

theorem scaled_id (B : F → V) {t : F} (ht : t ≠ 0) :
    Identity B (rescale t ht a) (rescale t ht b) (rescale t ht c) (rescale t ht d) ↔
      Identity B a b c d := by
  have he (x y : Point F) : (rescale t ht x).e (rescale t ht y) = x.e y := by
    simp only [Point.e,rescale,div_div_div_cancel_right₀ ht]
  have hx (x : Point F) : (rescale t ht x).x = x.x := by
    simp only [Point.x,rescale,← neg_div,div_div_div_cancel_right₀ ht]
  have hs (x y z u : Point F) :
      splitTerm B (rescale t ht x) (rescale t ht y) (rescale t ht z) (rescale t ht u)
        = splitTerm B x y z u := by
    simp only [splitTerm,rescale,div_mul_div_comm,div_div_div_cancel_right₀ (mul_ne_zero ht ht)]
  simp only [Identity,lhs,rhs,link,he,hx,hs]

theorem scaled_x {t : F} (ht : t ≠ 0) (a : Point F) : (rescale t ht a).x = a.x := by
  simp only [Point.x,rescale,← neg_div,div_div_div_cancel_right₀ ht]

end

#print axioms at_zero
#print axioms at_one
#print axioms at_mul
#print axioms at_add
#print axioms at_neg
#print axioms at_sub
#print axioms at_inv
#print axioms at_div
#print axioms at_def
#print axioms live_at
#print axioms live_mul
#print axioms live_inv
#print axioms live_div
#print axioms live_neg
#print axioms live_both
#print axioms trichotomy
#print axioms sp_at
#print axioms at_small
#print axioms at_small_div
#print axioms small_inv
#print axioms sp_inv
#print axioms one_minus
#print axioms poles
#print axioms sp_three
#print axioms simple_specializes
#print axioms same
#print axioms scaled_shape
#print axioms scaled_id
#print axioms scaled_x

end WeightProof.Trilog

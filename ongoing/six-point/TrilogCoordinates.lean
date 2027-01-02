import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
The 22-term relation of Kupers, Rudenko and Sierra in homogeneous coordinates. See the accompanying note for the connection to Gangl's symmetry.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace WeightProof.Trilog

/- A homogeneous version of the 22-term relation, including the exceptional locus where the common sum is zero. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

structure Point (F : Type) [Field F] where
  p : F
  q : F
  hp : p ≠ 0
  hq : q ≠ 0

def Point.x (a : Point F) := -a.p/a.q

def Point.e (a b : Point F) := a.p/b.q

structure Shape (a b c d : Point F) : Prop where
  ab : a.p+a.q = b.p+b.q
  bc : b.p+b.q = c.p+c.q
  cd : c.p+c.q = d.p+d.q
  cubic : b.q*c.q*d.q - a.p*c.q*d.q + a.p*b.p*d.q - a.p*b.p*c.p = 0

def EvenInv (B : F → V) : Prop := ∀ x : F, x ≠ 0 → B (x⁻¹) = B x

def link (B : F → V) (a b : Point F) := B (a.e b) + B (b.e a)

def splitTerm (B : F → V) (a b c d : Point F) :=
  B (a.p*b.p/(a.q*b.q)) + B (a.p*b.p/(c.q*d.q))

def lhs (B : F → V) (a b c d : Point F) :=
  B a.x + B b.x + B c.x + B d.x +
    link B a b + link B a c + link B a d + link B b c + link B b d + link B c d

def rhs (B : F → V) (a b c d : Point F) :=
  splitTerm B a b c d + splitTerm B a c b d + splitTerm B a d b c + 3 • B 1

def Identity (B : F → V) (a b c d : Point F) := lhs B a b c d = rhs B a b c d


variable {a b c d : Point F} {B : F → V}

theorem x_ne (s : Point F) : s.x ≠ 0 := div_ne_zero (neg_ne_zero.mpr s.hp) s.hq

theorem e_ne (s t : Point F) : s.e t ≠ 0 := div_ne_zero s.hp t.hq

theorem product (h : Shape a b c d) :
    a.p*b.p*c.p*d.p = a.q*b.q*c.q*d.q := by
  linear_combination -(d.p+d.q)*h.cubic - b.q*c.q*d.q*h.ab +
    (a.p*c.q*d.q - b.q*c.q*d.q)*h.bc +
    (-a.p*b.p*d.q + a.p*c.q*d.q - b.q*c.q*d.q)*h.cd

theorem cross (h : Shape a b c d) : a.x*b.x*c.x*d.x = 1 := by
  unfold Point.x
  rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,neg_mul_neg,mul_neg (a.p*b.p),neg_mul_neg,
    product h,div_self (mul_ne_zero (mul_ne_zero (mul_ne_zero a.hq b.hq) c.hq) d.hq)]

end

/- Adjacent transpositions preserve the cubic, the two types of terms for each partition, and the full expression. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {a b c d : Point F} {B : F → V}

theorem first (h : Shape a b c d) : Shape b a c d := by
  refine ⟨h.ab.symm,h.ab.trans h.bc,h.cd,?_⟩
  linear_combination h.cubic + c.q*d.q*h.ab

theorem middle (h : Shape a b c d) : Shape a c b d := by
  refine ⟨h.ab.trans h.bc,h.bc.symm,h.bc.trans h.cd,?_⟩
  linear_combination h.cubic - a.p*d.q*h.bc

theorem last (h : Shape a b c d) : Shape a b d c := by
  refine ⟨h.ab,h.bc.trans h.cd,h.cd.symm,?_⟩
  linear_combination h.cubic + a.p*b.p*h.cd

theorem complement (h : Shape a b c d) (he : EvenInv B) :
    splitTerm B a b c d = splitTerm B c d a b := by
  have ha := a.hq
  have hb := b.hq
  have hc := c.hq
  have hd := d.hq
  have ha' := a.hp
  have hb' := b.hp
  have hc' := c.hp
  have hd' := d.hp
  have h1 : (a.p*b.p/(a.q*b.q))⁻¹ = c.p*d.p/(c.q*d.q) := by
    field_simp
    linear_combination -product h
  have h2 : (a.p*b.p/(c.q*d.q))⁻¹ = c.p*d.p/(a.q*b.q) := by
    field_simp
    linear_combination -product h
  unfold splitTerm
  rw [← h1,← h2,he _ (by exact div_ne_zero (mul_ne_zero ha' hb') (mul_ne_zero ha hb)),
    he _ (by exact div_ne_zero (mul_ne_zero ha' hb') (mul_ne_zero hc hd))]

theorem switch_first (h : Shape a b c d) (he : EvenInv B) :
    Identity B b a c d ↔ Identity B a b c d := by
  have h1 : lhs B b a c d = lhs B a b c d := by unfold lhs link; abel
  have h2 : rhs B b a c d = rhs B a b c d := by
    unfold rhs
    rw [complement (middle (first h)) he,
      complement (middle (last (first h))) he]
    simp only [splitTerm,mul_comm b.p a.p,mul_comm b.q a.q]
    abel
  rw [Identity,h1,h2,Identity]

theorem switch_middle : Identity B a c b d ↔ Identity B a b c d := by
  have h1 : lhs B a c b d = lhs B a b c d := by unfold lhs link; abel
  have h2 : rhs B a c b d = rhs B a b c d := by
    simp only [rhs,splitTerm,mul_comm c.q b.q]
    abel
  rw [Identity,h1,h2,Identity]

theorem switch_last : Identity B a b d c ↔ Identity B a b c d := by
  have h1 : lhs B a b d c = lhs B a b c d := by unfold lhs link; abel
  have h2 : rhs B a b d c = rhs B a b c d := by
    simp only [rhs,splitTerm,mul_comm d.q c.q]
    abel
  rw [Identity,h1,h2,Identity]

end

/- The cyclic KRS presentation. The constant correction and the two negative summands per cycle are on the right. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {a b c d : Point F} {B : F → V}

def U (x z : F) : F := 1 - x + x*z

def positive (B : F → V) (x y z u w : F) : V :=
  B u + B (u/(z*x)) + B (w/(u*y)) + B (-w*x/u) + B x

def negative (B : F → V) (y z u w : F) : V := B (u/z) + B (w/(u*y*z))

def cyclic (B : F → V) (x y z u v w : F) : Prop :=
  B (-x*y*z) + positive B x y z u w + positive B y z x v u + positive B z x y w v =
    negative B y z u w + negative B z x v u + negative B x y w v + 3 • B 1

def R22 (B : F → V) : Prop :=
  ∀ x y z, x ≠ 0 → y ≠ 0 → z ≠ 0 → U x z ≠ 0 → U y x ≠ 0 → U z y ≠ 0 →
    cyclic B x y z (U x z) (U y x) (U z y)

theorem formula (h : Shape a b c d) : U (a.e c) (c.e b) = a.q/d.p := by
  have hb := b.hq
  have hc := c.hq
  have hd := d.hp
  unfold U Point.e
  field_simp
  linear_combination -(first (middle (last (middle h)))).cubic

omit [AddCommGroup V] in
theorem origin (h : Shape a b c d) (he : EvenInv B) :
    B (-(a.e c) * b.e a * c.e b) = B d.x := by
  rw [← he _ (x_ne d)]
  apply congrArg B
  have ha := a.hq
  have hb := b.hq
  have hc := c.hq
  have hd := d.hp
  unfold Point.x Point.e
  field_simp
  linear_combination -product h

end

/- Conversion to homogeneous coordinates, one cyclic summand at a time. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {a b c d : Point F} {B : F → V}

theorem left_packet (h : Shape a b c d) (he : EvenInv B) :
    positive B (a.e c) (b.e a) (c.e b) (a.q/d.p) (c.q/d.p) =
      B (d.e a) + B (b.e d) + B (b.e c) + B a.x + B (a.e c) := by
  have ha := a.hq
  have hb := b.hq
  have hc := c.hq
  have hd := d.hq
  have hu := a.hp
  have hv := b.hp
  have hw := c.hp
  have ht := d.hp
  have h1 : a.q/d.p = (d.e a)⁻¹ := by rw [Point.e,inv_div]
  have h2 : a.q/d.p/(c.e b * a.e c) = b.e d := by
    unfold Point.e
    field_simp
    linear_combination -product h
  have h3 : c.q/d.p/(a.q/d.p*b.e a) = (b.e c)⁻¹ := by unfold Point.e; field_simp
  have h4 : -(c.q/d.p)*a.e c/(a.q/d.p) = a.x := by unfold Point.x Point.e; field_simp
  rw [positive,h2,h3,h4,h1,he _ (e_ne d a),he _ (e_ne b c)]

theorem right_packet (h : Shape a b c d) (he : EvenInv B) :
    negative B (b.e a) (c.e b) (a.q/d.p) (c.q/d.p) =
      B (a.p*b.p/(c.q*d.q)) + B (b.p*c.p/(b.q*c.q)) := by
  have ha := a.hq
  have hb := b.hq
  have hc := c.hq
  have hv := b.hp
  have hw := c.hp
  have hd := d.hq
  have ht := d.hp
  have h1 : a.q/d.p/(c.e b) = a.p*b.p/(c.q*d.q) := by
    unfold Point.e
    field_simp
    linear_combination -product h
  have h2 : c.q/d.p/(a.q/d.p*b.e a*c.e b) = (b.p*c.p/(b.q*c.q))⁻¹ := by
    unfold Point.e
    field_simp
  rw [negative,h1,h2,he _ (div_ne_zero (mul_ne_zero hv hw) (mul_ne_zero hb hc))]

theorem shape_iff (h : Shape a b c d) (he : EvenInv B) :
    cyclic B (a.e c) (b.e a) (c.e b) (a.q/d.p) (b.q/d.p) (c.q/d.p) ↔
      Identity B a b c d := by
  have h1 := middle (first h)
  have h2 := first (middle h)
  rw [cyclic,origin h he,left_packet h he,left_packet h1 he,left_packet h2 he,
    right_packet h he,right_packet h1 he,right_packet h2 he]
  have hu : lhs B a b c d = B d.x +
      (B (d.e a) + B (b.e d) + B (b.e c) + B a.x + B (a.e c)) +
      (B (d.e b) + B (c.e d) + B (c.e a) + B b.x + B (b.e a)) +
      (B (d.e c) + B (a.e d) + B (a.e b) + B c.x + B (c.e b)) := by
    unfold lhs link
    abel
  rw [Identity,hu,rhs,complement (middle (last h)) he]
  apply iff_of_eq
  congr 1
  unfold splitTerm
  simp only [mul_comm a.p c.p,mul_comm a.q c.q]
  abel

end

/- Equivalence of the cyclic and homogeneous presentations, with all nonzero hypotheses explicit. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {a b c d : Point F} {B : F → V}

def R4 (B : F → V) : Prop := ∀ a b c d, Shape a b c d → Identity B a b c d

theorem homogeneous (he : EvenInv B) (hr : R22 B) : R4 B := by
  intro a b c d h
  have ha := formula h
  have hb := formula (middle (first h))
  have hc := formula (first (middle h))
  have h1 := hr _ _ _ (e_ne a c) (e_ne b a) (e_ne c b)
    (by rw [ha]; exact div_ne_zero a.hq d.hp)
    (by rw [hb]; exact div_ne_zero b.hq d.hp)
    (by rw [hc]; exact div_ne_zero c.hq d.hp)
  rw [ha,hb,hc] at h1
  exact (shape_iff h he).mp h1

theorem cyclic_of_homogeneous (he : EvenInv B) (hr : R4 B) : R22 B := by
  intro x y z hx hy hz hu hv hw
  let a : Point F := ⟨x * U z y,U x z,mul_ne_zero hx hw,hu⟩
  let b : Point F := ⟨y * U x z,U y x,mul_ne_zero hy hu,hv⟩
  let c : Point F := ⟨z * U y x,U z y,mul_ne_zero hz hv,hw⟩
  let d : Point F := ⟨1,x*y*z,one_ne_zero,mul_ne_zero (mul_ne_zero hx hy) hz⟩
  have h : Shape a b c d := by
    constructor <;> dsimp only [a,b,c,d,U] <;> ring
  have hf := (shape_iff h he).mpr (hr a b c d h)
  simpa only [a,b,c,d,Point.e,mul_div_cancel_right₀ _ hu,
    mul_div_cancel_right₀ _ hv,mul_div_cancel_right₀ _ hw,div_one] using hf

theorem equivalence (he : EvenInv B) : R22 B ↔ R4 B :=
  ⟨homogeneous he,cyclic_of_homogeneous he⟩

end

#print axioms x_ne
#print axioms e_ne
#print axioms product
#print axioms cross
#print axioms first
#print axioms middle
#print axioms last
#print axioms complement
#print axioms switch_first
#print axioms switch_middle
#print axioms switch_last
#print axioms formula
#print axioms origin
#print axioms left_packet
#print axioms right_packet
#print axioms shape_iff
#print axioms homogeneous
#print axioms cyclic_of_homogeneous
#print axioms equivalence

end WeightProof.Trilog

module

public import BeilinsonSoule.RulingDiagram

/-!
Three factors of an augmentation ideal with diagonal translation removed.
Work with commuting operators and the preimage W of the all-odd span on a
fixed seed. W is an additive subgroup, with no assumption that it is an
ideal. The inversion parity decomposition and group action are external.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Plane.Moment

variable {T R : Type*} [AddCommGroup T] [CommRing R]

structure Exponential (T R : Type*) [AddCommGroup T] [CommRing R] where
  x : T → R
  zero : x 0 = 1
  add : ∀ a b, x (a+b) = x a * x b

namespace Exponential

variable (p : Exponential T R)

def C (a : T) := p.x a + p.x (-a)
def D (a : T) := p.x a - p.x (-a)

theorem inv (a : T) : p.x a * p.x (-a) = 1 := by
  rw [← p.add,add_neg_cancel,p.zero]

theorem plus (a b : T) :
    2*p.D (a+b) = p.D a * p.C b + p.C a * p.D b := by
  simp only [C,D,neg_add,p.add]
  ring

theorem twiceC (a : T) : p.C (a+a) = p.C a * p.C a - 2 := by
  simp only [C,neg_add,p.add]
  calc
    _ = (p.x a + p.x (-a))*(p.x a + p.x (-a))-2*(p.x a*p.x (-a)) := by ring
    _ = _ := by rw [p.inv,mul_one]

theorem twiceD (a : T) : p.D (a+a) = p.C a * p.D a := by
  simp only [C,D,neg_add,p.add]
  ring

end Exponential

variable (p q : Exponential T R) (W : AddSubgroup R)

structure Panel (p q : Exponential T R) (W : AddSubgroup R) : Prop where
  split : ∀ x, 2*x ∈ W → x ∈ W
  left : ∀ a x, x ∈ W → p.C a * x ∈ W
  right : ∀ a x, x ∈ W → q.C a * x ∈ W
  total : ∀ a b, (p.x a*q.x a + p.x (-a)*q.x (-a))*p.D b ∈ W
  mixed : ∀ a b, p.C a*q.C a*p.D b ∈ W

namespace Panel

variable {p q W} (H : Panel p q W)

include H

theorem diagonal (a b : T) : p.D a * q.D a * p.D b ∈ W := by
  have t := H.total a b
  convert W.sub_mem (W.add_mem t t) (H.mixed a b) using 1
  simp only [Exponential.C,Exponential.D]
  ring

theorem cross (a b k : T) :
    p.C b*q.C a*(p.D a*q.D b*p.D k) +
    p.C a*q.C b*(p.D b*q.D a*p.D k) ∈ W := by
  have t := H.diagonal (a+b) k
  have u := H.left b _ (H.right b _ (H.diagonal a k))
  have v := H.left a _ (H.right a _ (H.diagonal b k))
  have r : 2*p.D (a+b)*(2*q.D (a+b))*p.D k ∈ W := by
    convert W.add_mem (W.add_mem t t) (W.add_mem t t) using 1
    ring
  rw [p.plus,q.plus] at r
  convert W.sub_mem (W.sub_mem r u) v using 1
  ring

def term (p q : Exponential T R) (a b k : T) :=
  p.C a*q.C b*q.C k*(p.D b*p.D k*q.D a)

theorem pair (a b k : T) : term p q a b k + term p q b a k ∈ W := by
  convert H.right k _ (H.cross a b k) using 1
  unfold term
  ring

theorem weighted (a b k : T) : term p q a b k ∈ W := by
  apply H.split
  convert W.sub_mem (W.add_mem (H.pair a b k) (H.pair a k b)) (H.pair b k a) using 1
  unfold term
  ring

theorem left_clear (half : ∀ a : T, ∃ t, t+t = a)
    (x : R) (hx : ∀ a, p.C a * (q.D a * x) ∈ W) (a : T) : q.D a * x ∈ W := by
  obtain ⟨t,rfl⟩ := half a
  have v := hx (t+t)
  rw [p.twiceC,q.twiceD] at v
  apply H.split
  rw [q.twiceD]
  convert W.sub_mem (H.left t _ (H.right t _ (hx t))) v using 1
  ring

theorem right_clear (half : ∀ a : T, ∃ t, t+t = a)
    (x : R) (hx : ∀ a, q.C a * (p.D a * x) ∈ W) (a : T) : p.D a * x ∈ W := by
  obtain ⟨t,rfl⟩ := half a
  have v := hx (t+t)
  rw [q.twiceC,p.twiceD] at v
  apply H.split
  rw [p.twiceD]
  convert W.sub_mem (H.right t _ (H.left t _ (hx t))) v using 1
  ring

/-- Two odd operators on the first factor and one on the second,
acting on a seed with respective parities even, odd, odd. -/
theorem three (half : ∀ a : T, ∃ t, t+t = a) (a b k : T) :
    p.D b * p.D k * q.D a ∈ W := by
  rw [mul_comm _ (q.D a)]
  apply H.left_clear half
  intro i
  have f : p.D b * (p.D k * p.C i * q.D i) ∈ W := by
    apply H.right_clear half
    intro j
    have g : p.D k * (q.C j * p.D j * p.C i * q.D i) ∈ W := by
      apply H.right_clear half
      intro l
      convert H.weighted i j l using 1
      unfold term
      ring
    convert g using 1
    ring
  convert f using 1
  ring

end Panel
end BeilinsonSoule.Plane.Moment

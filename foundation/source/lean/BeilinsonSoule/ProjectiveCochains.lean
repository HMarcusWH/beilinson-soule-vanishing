module

public import BeilinsonSoule.ProjectiveLine

/-!
Projectively invariant alternating cochains in degrees three and four.
All identities are on the full sets of tuples, including repetitions.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Farey

abbrev Four (F : Type*) := Option F → Option F → Option F → Option F → ℚ
abbrev Five (F : Type*) := Option F → Option F → Option F → Option F → Option F → ℚ

variable {F : Type*} [Field F]

structure IsFour (f : Four F) : Prop where
  left : ∀ a b c d, f b a c d = -f a b c d
  middle : ∀ a b c d, f a c b d = -f a b c d
  right : ∀ a b c d, f a b d c = -f a b c d
  inv : ∀ (m : Mob F) a b c d, f (m.act a) (m.act b) (m.act c) (m.act d) = f a b c d

structure IsFive (f : Five F) : Prop where
  first : ∀ a b c d e, f b a c d e = -f a b c d e
  second : ∀ a b c d e, f a c b d e = -f a b c d e
  third : ∀ a b c d e, f a b d c e = -f a b c d e
  last : ∀ a b c d e, f a b c e d = -f a b c d e
  inv : ∀ (m : Mob F) a b c d e,
    f (m.act a) (m.act b) (m.act c) (m.act d) (m.act e) = f a b c d e

def delta (f : Four F) : Five F := fun a b c d e =>
  f b c d e - f a c d e + f a b d e - f a b c e + f a b c d

def Closed (t : Five F) := ∀ a b c d e g,
  t b c d e g - t a c d e g + t a b d e g - t a b c e g + t a b c d g - t a b c d e = 0

def quad (h : F → ℚ) : Four F := fun a b c d => h (cr a b c d)

theorem quad_ok (h : F → ℚ) (hz : h 0 = 0) (hi : ∀ x, h x⁻¹ = -h x)
    (hs : ∀ x, h (1-x) = -h x) : IsFour (quad h) := by
  constructor
  · intro a b c d
    unfold quad
    rw [cr_swap12,hi]
  · intro a b c d
    unfold quad
    by_cases e : det a d * det b c = 0
    · simp [cr,det_swap b c,mul_neg,e,hz]
    · rw [cr_swap23 a b c d e,hs]
  · intro a b c d
    unfold quad
    rw [cr_swap34,hi]
  · intro m a b c d
    unfold quad
    rw [m.cr_act]

theorem IsFour.delta {f : Four F} (h : IsFour f) : IsFive (delta f) := by
  constructor
  · intro a b c d e
    unfold Farey.delta
    rw [h.left a b d e,h.left a b c e,h.left a b c d]
    ring
  · intro a b c d e
    unfold Farey.delta
    rw [h.left b c d e,h.middle a b c e,h.middle a b c d]
    ring
  · intro a b c d e
    unfold Farey.delta
    rw [h.middle b c d e,h.middle a c d e,h.right a b c d]
    ring
  · intro a b c d e
    unfold Farey.delta
    rw [h.right b c d e,h.right a c d e,h.right a b d e]
    ring
  · intro m a b c d e
    simp only [Farey.delta,h.inv]

theorem IsFive.sub {t u : Five F} (h : IsFive t) (k : IsFive u) : IsFive (t-u) := by
  constructor
  · intro a b c d e
    simp only [Pi.sub_apply,h.first a b c d e,k.first a b c d e,neg_sub_neg,neg_sub]
  · intro a b c d e
    simp only [Pi.sub_apply,h.second a b c d e,k.second a b c d e,neg_sub_neg,neg_sub]
  · intro a b c d e
    simp only [Pi.sub_apply,h.third a b c d e,k.third a b c d e,neg_sub_neg,neg_sub]
  · intro a b c d e
    simp only [Pi.sub_apply,h.last a b c d e,k.last a b c d e,neg_sub_neg,neg_sub]
  · intro m a b c d e
    simp only [Pi.sub_apply,h.inv,k.inv]

omit [Field F] in
theorem Closed.adjust {t : Five F} (ht : Closed t) (f : Four F) : Closed (t-delta f) := by
  intro a b c d e g
  simp only [Pi.sub_apply,delta]
  linear_combination ht a b c d e g

end BeilinsonSoule.Farey

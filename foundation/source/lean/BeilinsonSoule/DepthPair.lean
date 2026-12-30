module

public import BeilinsonSoule.FareySymbol

/-!
Two deep symbols for a very small first entry. The proof uses
two Steinberg identities for each of the two auxiliary parameters.
The zero element is outside the domain of every symbol law.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Depth

structure Pairing (F W : Type*) [Field F] [AddCommGroup W] where
  ev : F → F → W
  skew : ∀ a b, a ≠ 0 → b ≠ 0 → ev a b = -ev b a
  rel : ∀ a, a ≠ 0 → 1-a ≠ 0 → ev a (1-a) = 0
  mul : ∀ a b c, a ≠ 0 → b ≠ 0 → c ≠ 0 → ev a (b*c) = ev a b + ev a c

structure Group (F : Type*) [Field F] where
  ok : F → Prop
  nz : ∀ a, ok a → a ≠ 0
  one : ok 1
  div : ∀ a b, ok a → ok b → ok (a/b)

variable {F W : Type*} [Field F] [AddCommGroup W]

namespace Pairing

variable (B : Pairing F W)

theorem first {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    B.ev (a*b) c = B.ev a c + B.ev b c := by
  rw [B.skew _ _ (mul_ne_zero ha hb) hc,B.mul _ _ _ hc ha hb,
    B.skew a c ha hc,B.skew b c hb hc,neg_add]

theorem quotient {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    B.ev (a/b) c = B.ev a c - B.ev b c := by
  apply eq_sub_iff_add_eq.mpr
  rw [← B.first (div_ne_zero ha hb) hb hc,div_mul_cancel₀ _ hb]

def left (w g : F) := (1-g)/(1+w)
def right (w g : F) := (1+w/g)/(1+w)

theorem split_identity {w g : F}
    (hu : 1+w ≠ 0) (hg : g ≠ 0) (ha : 1-g ≠ 0) (hb : 1+w/g ≠ 0) :
    B.ev (1+w) g = B.ev (left w g) (right w g) := by
  have l : left w g ≠ 0 := div_ne_zero ha hu
  have r : right w g ≠ 0 := div_ne_zero hb hu
  have eq : 1-left w g = g * right w g := by
    unfold left right
    field_simp
    ring
  have st := B.rel _ l (by rw [eq]; exact mul_ne_zero hg r)
  have old := B.rel _ ha (by simpa using hg)
  rw [sub_sub_cancel] at old
  rw [eq,B.mul _ _ _ l hg r] at st
  have m : B.ev (left w g) g = B.ev (1-g) g - B.ev (1+w) g := B.quotient ha hu hg
  rw [m,old,zero_sub,neg_add_eq_zero] at st
  exact st

variable (D : Group F)

def admissible (w g : F) := g ≠ 0 ∧ D.ok (1-g) ∧ D.ok (1+w/g)

def Two (z : W) := ∃ a b c d, D.ok a ∧ D.ok b ∧ D.ok c ∧ D.ok d ∧
  z = B.ev a b - B.ev c d

theorem two {w f g : F} (hf : f ≠ 0) (hu : D.ok (1+w))
    (ok : admissible D w g) (ok' : admissible D w (f*g)) :
    B.Two D (B.ev (1+w) f) := by
  have h := D.nz _ hu
  refine ⟨left w (f*g),right w (f*g),left w g,right w g,
    D.div _ _ ok'.2.1 hu,D.div _ _ ok'.2.2 hu,D.div _ _ ok.2.1 hu,D.div _ _ ok.2.2 hu,?_⟩
  rw [← B.split_identity h ok'.1 (D.nz _ ok'.2.1) (D.nz _ ok'.2.2),
    ← B.split_identity h ok.1 (D.nz _ ok.2.1) (D.nz _ ok.2.2),
    B.mul _ _ _ h hf ok.1,add_sub_cancel_right]

end Pairing
end BeilinsonSoule.Depth

import PoleGamma

/-!
Two equal blocks for the variable and its inverse, and a determinant coordinate.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pole

open WeightProof.Socket WeightProof.Pass
variable {F : Type} [Field F]


open Matrix Polynomial WeightProof.Integral WeightProof.Polar

variable {m : ℕ}


abbrev Tags (m : ℕ) := More (Fin (m+m))
abbrev Full (F : Type) [Field F] (m : ℕ) := Vec F (Tags m)

def lo (i : Fin m) : Tags m := .inl (i.castAdd m)
def hi (i : Fin m) : Tags m := .inl (i.natAdd m)
def tip (m : ℕ) : Tags m := .inr 0

def triple {A : Type} (x y : Fin m → A) (z : A) : Tags m → A :=
  Sum.elim (Fin.append x y) (fun _ => z)

theorem at_lo {A : Type} (x y : Fin m → A) (z : A) (i : Fin m) :
    triple x y z (lo i) = x i := Fin.append_left _ _ _

theorem at_hi {A : Type} (x y : Fin m → A) (z : A) (i : Fin m) :
    triple x y z (hi i) = y i := Fin.append_right _ _ _

theorem at_tip {A : Type} (x y : Fin m → A) (z : A) :
    triple x y z (tip m) = z := rfl

theorem tags_cases (P : Tags m → Prop)
    (l : ∀ i, P (lo i)) (r : ∀ i, P (hi i)) (t : P (tip m)) : ∀ i, P i := by
  rintro (i|i)
  · exact Fin.addCases l r i
  · rw [Subsingleton.elim i 0]; exact t

def low (x : Full F m) (n : ℕ) (i : Fin m) : F := (x (lo i)).coeff n
def high (x : Full F m) (n : ℕ) (i : Fin m) : F := (x (hi i)).coeff n

theorem full_ext {x y : Full F m} (hl : ∀ n, low x n = low y n)
    (hr : ∀ n, high x n = high y n) (ht : x (tip m) = y (tip m)) : x=y := by
  funext k
  refine tags_cases (fun i => x i = y i) ?_ ?_ ht k
  · intro i
    exact Polynomial.ext fun n => congrFun (hl n) i
  · intro i
    exact Polynomial.ext fun n => congrFun (hr n) i

theorem tags_ext {A : Type} {x y : Tags m → A} (hl : ∀ i, x (lo i) = y (lo i))
    (hr : ∀ i, x (hi i) = y (hi i)) (ht : x (tip m) = y (tip m)) : x=y :=
  funext (tags_cases _ hl hr ht)

theorem lo_lo (i j : Fin m) : lo i = lo j ↔ i=j := by
  simp [lo]

theorem hi_hi (i j : Fin m) : hi i = hi j ↔ i=j := by
  simp [hi]

theorem lo_hi (i j : Fin m) : lo i ≠ hi j := by
  intro he
  have hh := congrArg Fin.val (Sum.inl.inj he)
  simp at hh
  omega

theorem tip_lo (i : Fin m) : tip m ≠ lo i := by simp [tip,lo]
theorem tip_hi (i : Fin m) : tip m ≠ hi i := by simp [tip,hi]

#print axioms at_lo
#print axioms at_hi
#print axioms at_tip
#print axioms tags_cases
#print axioms full_ext
#print axioms tags_ext
#print axioms lo_lo
#print axioms hi_hi
#print axioms lo_hi
#print axioms tip_lo
#print axioms tip_hi

end WeightProof.Pole

import PolarWedge
import PolarTensor

/-!
Virtual Adams substitutions in two variables. All equalities are in
rational primitive homology and work in field characteristic two as well.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Polar

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {k : ℕ}

def applyLeft (x : Hom G d) (f : G →* Single F n) (g : G →* Single F m) :=
  bil x (tens f f) g - (2 : ℚ) • bil x (exterior f) g

def substBoth (x : Hom G d) (f : G →* Single F n) (g : G →* Single F m) :=
  applyLeft x f (tens g g) - (2 : ℚ) • applyLeft x f (exterior g)

theorem applyLeft_join (hd : 0 < d) (x : Hom G d) (f : G →* Single F n)
    (g : G →* Single F m) (h : G →* Single F k) :
    applyLeft x (join f g) h = applyLeft x f h + applyLeft x g h := by
  have hr : Permuted (join (tens f f) (tens f g)) (tens f (join f g)) :=
    perm_trans (perm_join (perm_refl _) (perm_tens_swap f g))
      (perm_trans (perm_tens_join f g f) (perm_tens_swap ..))
  have hs : Permuted (join (tens f g) (tens g g)) (tens g (join f g)) :=
    perm_trans (perm_tens_join f g g) (perm_tens_swap ..)
  rw [applyLeft,← bil_perm x (perm_tens_join f g (join f g)),bil_join hd,
    ← bil_perm x hr,← bil_perm x hs,← bil_perm x (perm_wedge_join f g)]
  simp only [bil_join hd,applyLeft]
  module

theorem substBoth_join (hd : 0 < d) (x : Hom G d) (f : G →* Single F n)
    (g : G →* Single F m) (h : G →* Single F k) :
    substBoth x (join f g) h = substBoth x f h + substBoth x g h := by
  simp only [substBoth,applyLeft_join hd]
  module

theorem substBoth_symm (x : Hom G d) (f : G →* Single F n) (g : G →* Single F m) :
    substBoth x f g = substBoth x g f := by
  unfold substBoth applyLeft
  rw [bil_symm x (tens f f) (tens g g),bil_symm x (exterior f) (tens g g),
    bil_symm x (tens f f) (exterior g),bil_symm x (exterior f) (exterior g)]
  module

theorem substBoth_join_right (hd : 0 < d) (x : Hom G d) (f : G →* Single F n)
    (g : G →* Single F m) (h : G →* Single F k) :
    substBoth x f (join g h) = substBoth x f g + substBoth x f h := by
  rw [substBoth_symm,substBoth_join hd,substBoth_symm x g,substBoth_symm x h]

#print axioms applyLeft_join
#print axioms substBoth_join
#print axioms substBoth_symm
#print axioms substBoth_join_right

end WeightProof.Polar

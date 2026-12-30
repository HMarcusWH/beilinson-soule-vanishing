module

public import BeilinsonSoule.AngleCochain

/-!
The four entries of a direction of degree at most four have sum zero.
The three ways to split them into two pairs give the same answer, even
when halving is not unique. The proof uses no geometric input.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Angle

variable {T : Type*} [AddCommGroup T]

def HalfStable (H : Tr T) : Prop :=
  ∀ x y z a, a+a = 0 → H x (y+a) (z+a) = H x y z

structure Symmetric (S : Tr T) : Prop extends Parity S where
  left : ∀ x y z, S x y z = S y x z
  right : ∀ x y z, S x y z = S x z y
  halves : HalfStable S

theorem correct {H : Tr T} (p : Parity H) (s : ∀ x y z, H x y z = H x z y)
    (half : HalfStable H) (h : Faces H) :
    ∃ g : T → T → ℚ, Symmetric (H - gauge g) := by
  obtain ⟨g,_,_,hp,hl,hr⟩ := symmetrize p s h
  refine ⟨g,hp,hl,hr,?_⟩
  intro x y z a ha
  simp only [Pi.sub_apply,gauge,half x y z a ha,
    show y+a+(z+a) = y+z by rw [add_add_add_comm,ha,add_zero],
    show y+a-(z+a) = y-z by abel]

theorem Symmetric.shift {S : Tr T} (h : Symmetric S) (x y z a b : T)
    (ha : a + a = 0) (hb : b + b = 0) :
    S (x+a) (y+b) (z-a-b) = S x y z := by
  have ea := eq_neg_of_add_eq_zero_left ha
  have eb := eq_neg_of_add_eq_zero_left hb
  rw [show z-a-b = z+a+b by rw [sub_eq_add_neg,sub_eq_add_neg,← ea,← eb],
      h.halves _ _ _ _ hb,h.left,h.halves _ _ _ _ ha,h.left]

variable (half : T → T)

def four (S : Tr T) (a b c _d : T) : ℚ :=
  S (half (a+b)) (half (a+c)) (a - half (a+b) - half (a+c))

variable {half} (hh : ∀ u, half u + half u = u)

include hh in
theorem evaluate {S : Tr T} (hs : Symmetric S) (x y z : T) :
    four half S (x+y+z) (x-y-z) (-x+y-z) (-x-y+z) = S x y z := by
  unfold four
  rw [show x+y+z+(x-y-z) = x+x by abel,show x+y+z+(-x+y-z) = y+y by abel]
  let a := half (x+x) - x
  let b := half (y+y) - y
  have ha : a+a = 0 := by
    unfold a
    rw [sub_add_sub_comm,hh,sub_self]
  have hb : b+b = 0 := by
    unfold b
    rw [sub_add_sub_comm,hh,sub_self]
  have e := hs.shift x y z a b ha hb
  rw [show x+a = half (x+x) by unfold a; abel,
      show y+b = half (y+y) by unfold b; abel,
      show z-a-b = x+y+z-half (x+x)-half (y+y) by unfold a b; abel] at e
  exact e

def FourLaw (v : T → T → T → T → ℚ) : Prop :=
  ∀ a b c d, a+b+c+d = 0 →
    v a b c d = v b a c d ∧
    v a b c d = v a c b d ∧
    v a b c d = v a b d c ∧
    v (-a) (-b) (-c) (-d) = -v a b c d ∧
    (a+b = 0 → v a b c d = 0)

include hh in
theorem splitting {S : Tr T} (hs : Symmetric S) : FourLaw (four half S) := by
  intro a b c d e
  let x := half (a+b)
  let y := half (a+c)
  let z := a-x-y
  have hx : x+x = a+b := hh _
  have hy : y+y = a+c := hh _
  have ea : a = x+y+z := by unfold z; abel
  have eb : b = x-y-z := by
    unfold z
    rw [show x-y-(a-x-y) = x+x-a by abel, hx]
    abel
  have ec : c = -x+y-z := by
    unfold z
    rw [show -x+y-(a-x-y) = y+y-a by abel, hy]
    abel
  have ed : d = -x-y+z := by
    have ed' := eq_neg_of_add_eq_zero_right e
    rw [ed',ea,eb,ec]
    abel
  have ev := evaluate hh hs
  rw [ea,eb,ec,ed,ev]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have w := ev x (-z) (-y)
    rw [hs.second,hs.third,hs.right x z y, neg_neg] at w
    rw [show x + -z + -y = x-y-z by abel,
        show x - -z - -y = x+y+z by abel,
        show -x + -z - -y = -x+y-z by abel,
        show -x - -z + -y = -x-y+z by abel] at w
    exact w.symm
  · have w := ev y x z
    rw [hs.left,add_comm y x,show y-x-z = -x+y-z by abel,
        show -y+x-z = x-y-z by abel,show -y-x+z = -x-y+z by abel] at w
    exact w.symm
  · have w := ev x z y
    rw [hs.right,show x+z+y = x+y+z by abel,show x-z-y = x-y-z by abel,
        show -x+z-y = -x-y+z by abel,show -x-z+y = -x+y-z by abel] at w
    exact w.symm
  · have w := ev (-x) (-y) (-z)
    rw [hs.first,hs.second,hs.third,neg_neg (-(S x y z)),
        show -x + -y + -z = -(x+y+z) by abel,
        show -x - -y - -z = -(x-y-z) by abel,
        show - -x + -y - -z = -(-x+y-z) by abel,
        show - -x - -y + -z = -(-x-y+z) by abel] at w
    exact w
  · intro eq
    rw [show x+y+z+(x-y-z) = x+x by abel] at eq
    have e' := hs.first x y z
    rw [← eq_neg_of_add_eq_zero_left eq] at e'
    linarith

variable (half)

def splitValue (H : Tr T) (x r s : T) : ℚ :=
  H x (half (r+s)) (r - half (r+s))

def angle (v : T → T → T → T → ℚ) (x r s : T) : ℚ :=
  v (x+r) (x-r) (-(x-s)) (-(x+s))

variable {half}

include hh in
theorem primitive4 {H : Tr T} (p : Parity H) (s : ∀ x y z, H x y z = H x z y)
    (fixed : HalfStable H) (h : Faces H) :
    ∃ v, FourLaw v ∧ ∀ x a b c,
      splitValue half H x a b + splitValue half H x b c + splitValue half H x c a =
      angle v x a b + angle v x b c + angle v x c a := by
  obtain ⟨g,hs⟩ := correct p s fixed h
  refine ⟨four half (H - gauge g),splitting hh hs,?_⟩
  have step (x r t : T) :
      angle (four half (H - gauge g)) x r t = splitValue half H x r t - (g x r - g x t) := by
    let y := half (r+t)
    let z := r-y
    have e : y+y = r+t := hh _
    have eu : y+z = r := by unfold z; abel
    have ev : y-z = t := by
      unfold z
      rw [show y-(r-y) = y+y-r by abel,e]
      abel
    have w := evaluate hh hs x y z
    rw [show x+y+z = x+r by rw [add_assoc,eu],
        show x-y-z = x-r by rw [← sub_add_eq_sub_sub,eu],
        show -x+y-z = -(x-t) by rw [show -x+y-z = -x+(y-z) by abel,ev]; abel,
        show -x-y+z = -(x+t) by rw [show -x-y+z = -x-(y-z) by abel,ev]; abel] at w
    simp only [Pi.sub_apply,gauge,eu,ev] at w
    exact w
  intro x a b c
  rw [step,step,step]
  abel

end BeilinsonSoule.Angle

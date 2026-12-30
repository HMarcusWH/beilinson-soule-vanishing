module

public import BeilinsonSoule.SixLabels

/-!
The pencil form of the six-label equation. Labels of points on the
unit circle are written in additive notation. The algebra of these
identities applies to any abelian group. Incidence of geometric
pairs is handled separately.
-/

@[expose] public section

namespace BeilinsonSoule.Six

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V]

def wt (X : G × G) : G := X.1+X.2

def pencil (k : G) (X Y Z : G × G) : Labels G :=
  ⟨k+wt Y+X.1,k+wt Y+X.2,k+wt Z+Y.1,k+wt Z+Y.2,k+wt X+Z.1,k+wt X+Z.2⟩

def normal (k : G) (X Y Z : G × G) := k+k = -(wt X+wt Y+wt Z)

theorem pencil_total (k : G) (X Y Z : G × G) (h : normal k X Y Z) :
    total (pencil k X Y Z) = 0 := by
  calc
    _ = (k+k+ (wt X+wt Y+wt Z))+(k+k+ (wt X+wt Y+wt Z))+
        (k+k+ (wt X+wt Y+wt Z)) := by simp only [pencil,total,wt]; abel
    _ = _ := by unfold normal at h; rw [h]; abel

theorem renormalize (p k : G) (X Y Z : G × G) :
    pencil (k-p-p-p) (X.1+p,X.2+p) (Y.1+p,Y.2+p) (Z.1+p,Z.2+p) = pencil k X Y Z := by
  simp only [pencil,wt]
  congr 1 <;> abel

theorem reverse_pencil (k : G) (X Y Z : G × G) (h : normal k X Y Z) :
    pencil k X Z Y = let t := pencil k X Y Z
      ⟨-t.b,-t.a,-t.f,-t.e,-t.d,-t.c⟩ := by
  suffices hh : ∀ a b c d : G, k+a+b = -(k+c+d) ↔ a+b+c+d = wt X+wt Y+wt Z by
    simp only [pencil, Labels.mk.injEq, hh,wt]
    exact ⟨by abel,by abel,by abel,by abel,by abel,by abel⟩
  intro a b c d
  rw [← add_eq_zero_iff_eq_neg, show k+a+b+(k+c+d) = (k+k)+(a+b+c+d) by abel,
      show k+k = _ from h, neg_add_eq_zero, eq_comm]

def groupOne (x : Labels G) : G × G := (x.a,x.b)
def groupTwo (x : Labels G) : G × G := (-x.d,-x.c)
def groupThree (x : Labels G) : G × G := (x.a+x.b+x.e,x.a+x.b+x.f)
def scale (x : Labels G) := x.c+x.d-(x.a+x.b)

theorem reconstruct (x : Labels G) (h : total x = 0) :
    normal (scale x) (groupOne x) (groupThree x) (groupTwo x) ∧
    pencil (scale x) (groupOne x) (groupThree x) (groupTwo x) =
      ⟨x.a,x.b,x.e,x.f,x.c,x.d⟩ := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  simp only [total] at h
  have hf : f = -(a+b+c+d+e) := by
    calc
      _ = a+b+c+d+e+f - (a+b+c+d+e) := by abel
      _ = _ := by rw [h, zero_sub]
  subst f
  simp only [groupOne, groupTwo, groupThree, scale, normal, pencil, wt]
  exact ⟨by abel, by congr 1 <;> abel⟩

theorem projective_triangle (t : Chart G) (a : G) (h : a+a = rad t) :
    let k := a+t.B+t.E-t.A
    let x := expand t a
    let X := (t.A-t.E, -t.B)
    let Y := (t.C-t.E, -t.D)
    let Z := (-t.E, (0 : G))
    normal k X Y Z ∧ pencil k X Y Z = ⟨x.b,x.e,x.f,x.d,x.c,x.a⟩ := by
  obtain ⟨A,B,C,D,E⟩ := t
  simp only [rad] at h
  have hD : D = a+a-A-E+B+C := by rw [h]; abel
  subst D
  simp only [normal, pencil, expand, wt]
  exact ⟨by abel, by congr 1 <;> abel⟩

def edge (h : G → V) (X Y : G × G) : V :=
  h (Y.1-X.1) + h (Y.1-X.2) + h (Y.2-X.1) + h (Y.2-X.2) + h (wt X-wt Y)

theorem edge_skew (h : G → V) (odd : ∀ x, h (-x) = -h x) (X Y : G × G) :
    edge h X Y = -edge h Y X := by
  simp only [edge,neg_add,← odd, neg_sub]
  abel

theorem pencil_moment (h : G → V) (k : G) (X Y Z : G × G) (hn : normal k X Y Z) :
    pairs h (pencil k X Y Z) = edge h X Y + edge h Y Z + edge h Z X := by
  have hh (a b c d : G) : k+a+b+(k+c+d) = -(wt X+wt Y+wt Z)+(a+b+c+d) := by
    rw [show k+a+b+(k+c+d) = (k+k)+(a+b+c+d) by abel, show k+k = _ from hn]
  simp only [pairs,pencil,hh,edge,wt]
  rw [show -((X.1+X.2)+(Y.1+Y.2)+(Z.1+Z.2))+
      ((Y.1+Y.2)+X.1+(Y.1+Y.2)+X.2) = (Y.1+Y.2)-(Z.1+Z.2) by abel]
  rw [show -((X.1+X.2)+(Y.1+Y.2)+(Z.1+Z.2))+
      ((Y.1+Y.2)+X.1+(Z.1+Z.2)+Y.1) = Y.1-X.2 by abel]
  rw [show -((X.1+X.2)+(Y.1+Y.2)+(Z.1+Z.2))+
      ((Y.1+Y.2)+X.1+(Z.1+Z.2)+Y.2) = Y.2-X.2 by abel]
  rw [show -((X.1+X.2)+(Y.1+Y.2)+(Z.1+Z.2))+
      ((Y.1+Y.2)+X.1+(X.1+X.2)+Z.1) = X.1-Z.2 by abel]
  rw [show -((X.1+X.2)+(Y.1+Y.2)+(Z.1+Z.2))+
      ((Y.1+Y.2)+X.1+(X.1+X.2)+Z.2) = X.1-Z.1 by abel]
  rw [show -((X.1+X.2)+(Y.1+Y.2)+(Z.1+Z.2))+
      ((Y.1+Y.2)+X.2+(Z.1+Z.2)+Y.1) = Y.1-X.1 by abel]
  rw [show -((X.1+X.2)+(Y.1+Y.2)+(Z.1+Z.2))+
      ((Y.1+Y.2)+X.2+(Z.1+Z.2)+Y.2) = Y.2-X.1 by abel]
  rw [show -((X.1+X.2)+(Y.1+Y.2)+(Z.1+Z.2))+
      ((Y.1+Y.2)+X.2+(X.1+X.2)+Z.1) = X.2-Z.2 by abel]
  rw [show -((X.1+X.2)+(Y.1+Y.2)+(Z.1+Z.2))+
      ((Y.1+Y.2)+X.2+(X.1+X.2)+Z.2) = X.2-Z.1 by abel]
  rw [show -((X.1+X.2)+(Y.1+Y.2)+(Z.1+Z.2))+
      ((Z.1+Z.2)+Y.1+(Z.1+Z.2)+Y.2) = (Z.1+Z.2)-(X.1+X.2) by abel]
  rw [show -((X.1+X.2)+(Y.1+Y.2)+(Z.1+Z.2))+
      ((Z.1+Z.2)+Y.1+(X.1+X.2)+Z.1) = Z.1-Y.2 by abel]
  rw [show -((X.1+X.2)+(Y.1+Y.2)+(Z.1+Z.2))+
      ((Z.1+Z.2)+Y.1+(X.1+X.2)+Z.2) = Z.2-Y.2 by abel]
  rw [show -((X.1+X.2)+(Y.1+Y.2)+(Z.1+Z.2))+
      ((Z.1+Z.2)+Y.2+(X.1+X.2)+Z.1) = Z.1-Y.1 by abel]
  rw [show -((X.1+X.2)+(Y.1+Y.2)+(Z.1+Z.2))+
      ((Z.1+Z.2)+Y.2+(X.1+X.2)+Z.2) = Z.2-Y.1 by abel]
  rw [show -((X.1+X.2)+(Y.1+Y.2)+(Z.1+Z.2))+
      ((X.1+X.2)+Z.1+(X.1+X.2)+Z.2) = (X.1+X.2)-(Y.1+Y.2) by abel]
  abel

def boundary (f : (G × G) → (G × G) → G × G → V) (X Y Z W : G × G) :=
  f Y Z W - f X Z W + f X Y W - f X Y Z

theorem pencil_closed (h : G → V) (odd : ∀ x, h (-x) = -h x)
    (k : (G × G) → (G × G) → G × G → G)
    (hk : ∀ X Y Z, normal (k X Y Z) X Y Z) (X Y Z W : G × G) :
    boundary (fun A B C => pairs h (pencil (k A B C) A B C)) X Y Z W = 0 := by
  simp only [boundary, pencil_moment h _ _ _ _ (hk ..)]
  rw [edge_skew h odd W Y,edge_skew h odd Z X]
  abel

end BeilinsonSoule.Six

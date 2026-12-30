module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic.Abel

/-!
The projective list calculation. The first part works modulo boundaries of
commuting squares in an arbitrary abelian group. The second part records the
contraction identity on the exterior algebra as an operator identity.
-/

@[expose] public section

namespace BeilinsonSoule.Projective

variable {T A : Type*} [AddCommGroup T] [AddCommGroup A]

structure Edges (T A : Type*) [AddCommGroup T] [AddCommGroup A] where
  edge : T → T → A
  back : ∀ p x, edge (p+x) (-x) = -edge p x
  square : ∀ p x y, edge p x + edge (p+x) y = edge p y + edge (p+y) x

namespace Edges

variable (e : Edges T A)

def path (p : T) : List T → A
  | [] => 0
  | x :: l => e.edge p x + path (p+x) l

theorem append (p : T) (l k : List T) :
    e.path p (l ++ k) = e.path p l + e.path (p+l.sum) k := by
  induction l generalizing p with
  | nil => simp [path]
  | cons a l ih => simp [path, ih, add_assoc]

theorem reorder {l k : List T} (h : l.Perm k) (p : T) : e.path p l = e.path p k := by
  induction h generalizing p with
  | nil => rfl
  | cons a h ih => simp [path, ih]
  | swap a b l =>
    simp only [path, ← add_assoc]
    rw [e.square, show p+b+a = p+a+b by abel]
  | trans _ _ h₁ h₂ => exact (h₁ p).trans (h₂ p)

def undo (l : List T) := (l.map Neg.neg).reverse

theorem sum_undo (l : List T) : (undo l).sum = -l.sum := by
  induction l with
  | nil => simp [undo]
  | cons a l ih =>
    rw [show undo (a :: l) = undo l ++ [-a] by simp [undo], List.sum_append, ih]
    simp [add_comm]


theorem reverse_path (p : T) (l : List T) :
    e.path (p+l.sum) (undo l) = -e.path p l := by
  induction l generalizing p with
  | nil => simp [undo, path]
  | cons x l ih =>
    rw [List.sum_cons, ← add_assoc]
    have r : undo (x :: l) = undo l ++ [-x] := by simp [undo]
    have u := sum_undo l
    rw [r, e.append, ih, u, add_neg_cancel_right]
    simp only [path, e.back, add_zero, neg_add_rev]

/-- An edge (p,x) has source p and target p+x. Conjugate it to a
triangle based at zero. -/
def spell : List (T × T) → List T
  | [] => []
  | (p,x) :: l => p :: x :: -(p+x) :: spell l

def src (l : List (T × T)) := l.map Prod.fst
def dst (l : List (T × T)) := l.map fun i => i.1+i.2
def steps (l : List (T × T)) := l.map Prod.snd

theorem returns (l : List (T × T)) : (spell l).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨p,x⟩ := a
    simp only [spell, List.sum_cons, ih]; abel

theorem spell_perm (l : List (T × T)) :
    (spell l).Perm (src l ++ steps l ++ (dst l).map Neg.neg) := by
  classical
  rw [List.perm_iff_count]
  intro a
  induction l with
  | nil => simp [spell, src, dst, steps]
  | cons i l ih =>
    obtain ⟨p,x⟩ := i
    simp only [spell, List.count_cons, ih, src, dst, steps, List.map_cons,
      List.count_append]
    omega

omit [AddCommGroup T] in
theorem reverse_perm' (l : List T) : l.reverse.Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    rw [List.reverse_cons]
    exact (ih.append_right [a]).trans List.perm_append_comm


theorem spell_undo (l : List (T × T)) (ends : (src l).Perm (dst l))
    (labels : (steps l).Perm ((steps l).map Neg.neg)) :
    (spell l).Perm (undo (spell l)) := by
  have s := spell_perm l
  have p := (reverse_perm' _).trans ((s.map Neg.neg).symm.trans (reverse_perm' _).symm)
  unfold undo
  refine s.trans (List.Perm.trans ?_ p)
  simp only [List.map_append, List.reverse_append, List.map_map,
    Function.comp_def, neg_neg]
  have hid (l' : List T) : l'.map (fun x => x) = l' := by
    induction l' with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, ih]
  rw [hid]
  rw [← List.append_assoc]
  exact ((ends.trans (reverse_perm' _).symm).append
    (labels.trans (reverse_perm' _).symm)).append
      ((ends.symm.map Neg.neg).trans (reverse_perm' _).symm)

theorem read (l : List (T × T)) :
    e.path 0 (spell l) = ((src l).map (e.edge 0)).sum +
      (l.map (fun i => e.edge i.1 i.2)).sum - ((dst l).map (e.edge 0)).sum := by
  induction l with
  | nil => simp [spell, path, src, dst]
  | cons a l ih =>
    obtain ⟨p,x⟩ := a
    have r : e.edge (p+x) (-(p+x)) = -e.edge 0 (p+x) := by
      simpa only [zero_add] using e.back 0 (p+x)
    simp only [spell, path, zero_add, r, add_neg_cancel, ih, src, dst,
      List.map_cons, List.sum_cons]
    abel

/-- After clearing denominators the balance and the zero displacement
are permutation witnesses. The formula keeps its factor of two. -/
theorem balanced (l : List (T × T)) (ends : (src l).Perm (dst l))
    (labels : (steps l).Perm ((steps l).map Neg.neg)) :
    (l.map (fun i => e.edge i.1 i.2)).sum + (l.map (fun i => e.edge i.1 i.2)).sum = 0 := by
  have h := e.reverse_path 0 (spell l)
  rw [returns l, add_zero, ← e.reorder (spell_undo l ends labels), e.read,
      (ends.map (e.edge 0)).sum_eq, add_comm, add_sub_cancel_right] at h
  exact eq_neg_iff_add_eq_zero.mp h

end Edges

/-- Multiplication by a plus eigenvector with d_U-value one is h. -/
structure Operators (A : Type*) [AddCommGroup A] where
  U : A →+ A
  V : A →+ A
  J : A →+ A
  h : A →+ A
  pos : ∀ a, J (U a) = U (J a)
  neg : ∀ a, J (V a) = -V (J a)
  equiv : ∀ a, J (h a) = h (J a)
  unit : ∀ a, U (h a) = a - h (U a)
  zeros : ∀ a, V (h a) = -h (V a)

namespace Operators

variable (o : Operators A)

def d (a : A) := o.U a + o.V a

/-- Twice the signed projection. The equality is valid without division
by two, including when two is not a unit in the coefficients. -/
theorem fill (z r : A) (hz : o.J z = -z) (hr : o.J r = r)
    (matchRows : o.U z = o.V r) :
    o.d (o.h (z-r)) - o.J (o.d (o.h (z-r))) = z + z := by
  simp only [d, map_add, o.pos, o.neg, o.equiv, map_sub, hz, hr, map_neg,
    o.unit, o.zeros, matchRows]
  abel

end Operators

end BeilinsonSoule.Projective

#print axioms BeilinsonSoule.Projective.Edges.balanced
#print axioms BeilinsonSoule.Projective.Operators.fill

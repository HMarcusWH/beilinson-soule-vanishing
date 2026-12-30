module

public import BeilinsonSoule.UnshufflePrism

/-!
Scalar anticommutators and linear dependencies of the letters are preserved
by the normalized sum. Each relation is required inside every word.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Unshuffle

open Finset

variable {α F : Type*} [Field F]

def Gram (B : α → α → F) (f : List α → F) : Prop :=
  ∀ (u : List α) (a b : α) (v : List α),
    f (u ++ a :: b :: v) + f (u ++ b :: a :: v) = B a b * f (u ++ v)

def Letters (Z : Finset α) (p : α → α → F) (f : List α → F) : Prop :=
  ∀ (u : List α) (a : α) (v : List α),
    f (u ++ a :: v) = ∑ i ∈ Z, p a i * f (u ++ i :: v)

variable (c : Scale F)

def evaluate (u : List α) : Pair α F →ₗ[F] F where
  toFun g := walk c id (fun _ => false) g u [] []
  map_add' := by
    intro g h
    suffices ∀ x y, walk c id (fun _ => false) (g + h) u x y =
        walk c id (fun _ => false) g u x y + walk c id (fun _ => false) h u x y
      from this [] []
    induction u with
    | nil => exact fun _ _ => rfl
    | cons a t ih => intros; simp only [walk, act, Bool.false_eq_true, ite_false, ih]; ring
  map_smul' := by
    intro a g
    suffices ∀ x y, walk c id (fun _ => false) (a • g) u x y =
        a * walk c id (fun _ => false) g u x y from this [] []
    induction u with
    | nil => exact fun _ _ => rfl
    | cons i t ih => intros; simp only [walk, act, Bool.false_eq_true, ite_false, ih]; ring

variable {B : α → α → F} {f : List α → F} {Z : Finset α} {p : α → α → F}

theorem gramStep (h : Gram B f) (a b : α) :
    act c a false (act c b false (base f)) + act c b false (act c a false (base f)) =
    B a b • base f := by
  funext u v
  have P := h u a b v
  have Q : f (u ++ (v ++ [a,b])) + f (u ++ (v ++ [b,a])) = B a b * f (u ++ v) := by
    simpa [List.append_assoc] using h (u ++ v) a b []
  simp only [act, Bool.false_eq_true, ite_false, base, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    sign_push, List.append_assoc, List.singleton_append]
  calc
    _ = c.s * c.s * ((sign F v * sign F v) *
          (f (u ++ a :: b :: v) + f (u ++ b :: a :: v)) +
          (f (u ++ (v ++ [a,b])) + f (u ++ (v ++ [b,a])))) := by ring
    _ = (c.s * c.s + c.s * c.s) * (B a b * f (u ++ v)) := by
      rw [P, Q, sign_mul]; ring
    _ = _ := by rw [c.double, one_mul]

theorem gramEnd (h : Gram B f) (u : List α) (a b : α) :
    sumOp c f (u ++ [a,b]) + sumOp c f (u ++ [b,a]) = B a b * sumOp c f u := by
  have e := congrArg (evaluate c u) (gramStep c h a b)
  rw [map_add, map_smul] at e
  unfold sumOp out
  rw [walkApp, walkApp _ _ _ _ u [b,a]]
  exact e

theorem rotateBack (h : Law f) (u v t : List α) :
    f (u ++ t ++ v) = sign F (u ++ t) * f ((v ++ u) ++ t) := by
  rw [rotate h.turn, List.append_assoc v]

theorem gram (law : Law f) (h : Gram B f) : Gram B (sumOp c f) := by
  intro u a b v
  have r := outTurn c id (fun _ => false) law
  have e (i j : α) :
      sumOp c f (u ++ i :: j :: v) = sign F u * sumOp c f ((v ++ u) ++ [i,j]) := by
    have d := rotate r (u ++ [i,j]) v
    simpa [List.append_assoc, sign, pow_add, sumOp] using d
  rw [e, e, ← mul_add, gramEnd c h, show sumOp c f (u ++ v) = _ from rotate r u v]
  unfold sumOp
  ring

theorem lettersStep (h : Letters Z p f) (a : α) :
    act c a false (base f) = ∑ i ∈ Z, p a i • act c i false (base f) := by
  funext u v
  have R : f (u ++ (v ++ [a])) = ∑ i ∈ Z, p a i * f (u ++ (v ++ [i])) := by
    simpa [List.append_assoc] using h (u ++ v) a []
  simp only [act, Bool.false_eq_true, ite_false, base, sum_apply, Pi.smul_apply, smul_eq_mul,
    List.append_assoc, List.singleton_append]
  rw [h u a v, R, mul_sum, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem lettersEnd (h : Letters Z p f) (u : List α) (a : α) :
    sumOp c f (u ++ [a]) = ∑ i ∈ Z, p a i * sumOp c f (u ++ [i]) := by
  have e := congrArg (evaluate c u) (lettersStep c h a)
  rw [map_sum] at e
  simp only [map_smul, smul_eq_mul] at e
  simp only [sumOp, out, walkApp]
  exact e

theorem letters (law : Law f) (h : Letters Z p f) : Letters Z p (sumOp c f) := by
  intro u a v
  have r := outTurn c id (fun _ => false) law
  have e (i : α) :
      sumOp c f (u ++ i :: v) = -sign F u * sumOp c f ((v ++ u) ++ [i]) := by
    have d := rotate r (u ++ [i]) v
    simpa [List.append_assoc, sumOp] using d
  rw [e, lettersEnd c h, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [e]
  ring

end BeilinsonSoule.Unshuffle

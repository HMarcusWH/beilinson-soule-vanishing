module

public import BeilinsonSoule.Projective
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
Two bounded families for the affine equation. The scalar proof uses
permutations of finite lists, so it works over arbitrary abelian groups.
The position calculation is over a finite set with two extra positions.
-/

@[expose] public section

namespace BeilinsonSoule.Affine

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A]

namespace Scalar

/-- The first equality tests the six-term combination. The second tests
the eight-term one. The index group is written additively. -/
structure Tests (F : G → G → A) : Prop where
  six : ∀ a b, F a b - F a 0 - F 0 b = F b a - F b 0 - F 0 a
  eight : ∀ a b c, F (a+c) b - F c b - F (a+c) 0 + F c 0 =
    F a (b+c) - F a c - F 0 (b+c) + F 0 c

def L (F : G → G → A) (a b : G) := F a b - F a 0 - F 0 b + F 0 0

variable {F : G → G → A}

theorem symm (e : Tests F) (a b : G) : L F a b = L F b a := by
  unfold L
  rw [e.six]

theorem assoc (e : Tests F) (a b c : G) :
    L F a b + L F (a+b) c = L F b c + L F a (b+c) := by
  have eq := e.eight a c b
  rw [add_comm c b] at eq
  apply sub_eq_zero.mp
  calc
    _ = (F (a+b) c - F b c - F (a+b) 0 + F b 0) -
        (F a (b+c) - F a b - F 0 (b+c) + F 0 b) := by unfold L; abel
    _ = 0 := sub_eq_zero.mpr eq

def cost (F : G → G → A) (p : G) : List G → A
  | [] => 0
  | x :: xs => L F p x + cost F (p+x) xs

theorem perm (e : Tests F) {l m : List G} (h : l.Perm m) (p : G) :
    cost F p l = cost F p m := by
  induction h generalizing p with
  | nil => rfl
  | cons a _ ih => simp only [cost, ih]
  | swap a b l =>
    simp only [cost, ← add_assoc]
    rw [assoc e p b a, assoc e p a b, symm e b a, add_comm b a,
        show p+b+a = p+a+b by abel]
  | trans _ _ h₁ h₂ => exact (h₁ p).trans (h₂ p)

def flat : List (G × G) → List G
  | [] => []
  | (a,b) :: l => a :: b :: flat l

abbrev lefts (l : List (G × G)) := l.map Prod.fst
abbrev rights (l : List (G × G)) := l.map Prod.snd
abbrev totals (l : List (G × G)) := l.map (fun x => x.1+x.2)

omit [AddCommGroup G] in
theorem split (l : List (G × G)) : (flat l).Perm (lefts l ++ rights l) := by
  classical
  rw [List.perm_iff_count]
  intro a
  induction l with
  | nil => simp [flat, lefts, rights]
  | cons h l ih =>
    obtain ⟨x,y⟩ := h
    simp only [flat, List.count_cons, ih, lefts, rights, List.map_cons, List.count_append]
    omega

theorem merge (e : Tests F) (l : List (G × G)) (p : G) :
    cost F p (flat l) = (l.map (fun x => L F x.1 x.2)).sum + cost F p (totals l) := by
  induction l generalizing p with
  | nil => simp [flat, totals, cost]
  | cons h l ih =>
    obtain ⟨a,b⟩ := h
    simp only [flat, cost, List.map_cons, List.sum_cons, ih, totals]
    rw [add_assoc p a b]
    have eq := assoc e p a b
    rw [show L F (p+a) b = L F a b + L F p (a+b) - L F p a from by
          rw [← eq]; abel]
    abel

theorem expand (F : G → G → A) (l : List (G × G)) :
    (l.map (fun x => F x.1 x.2)).sum =
    (l.map (fun x => L F x.1 x.2)).sum + ((lefts l).map (fun a => F a 0)).sum +
      ((rights l).map (fun b => F 0 b - F 0 0)).sum := by
  induction l with
  | nil => simp [lefts, rights]
  | cons h l ih =>
    obtain ⟨x,y⟩ := h
    simp only [List.map_cons, List.sum_cons, ih, lefts, rights]
    unfold L; abel

/-- Passing to the quotient by the six- and eight-term arrays proves
generation of all arrays with the three stated marginal equations. -/
theorem trades (e : Tests F) (l m : List (G × G))
    (h₁ : (lefts l).Perm (lefts m)) (h₂ : (rights l).Perm (rights m))
    (h₃ : (totals l).Perm (totals m)) :
    (l.map (fun x => F x.1 x.2)).sum = (m.map (fun x => F x.1 x.2)).sum := by
  have h := perm e ((split l).trans ((h₁.append h₂).trans (split m).symm)) 0
  rw [merge e, merge e, perm e h₃] at h
  rw [expand F l, expand F m, add_right_cancel h,
    (h₁.map (fun a => F a 0)).sum_eq, (h₂.map (fun b => F 0 b - F 0 0)).sum_eq]

end Scalar


namespace Position

variable {ι R S : Type*} [Fintype ι] [AddCommGroup R] [AddCommGroup S]

def row (a : ι → ι → R) (i : ι) := ∑ j, a i j

/-- An odd coefficient matrix has total zero in any group without 2-torsion. -/
theorem total (a : ι → ι → R) (e : ι ≃ ι)
    (odd : ∀ i j, a (e i) (e j) = -a i j)
    (two : ∀ z : R, z = -z → z = 0) : ∑ i, row a i = 0 := by
  apply two
  have h : ∀ i, row a (e i) = -row a i := by
    intro i
    unfold row
    rw [← Equiv.sum_comp e (a (e i))]
    simp only [odd, Finset.sum_neg_distrib]
  calc
    _ = ∑ i, row a (e i) := (Equiv.sum_comp e (row a)).symm
    _ = _ := by simp only [h, Finset.sum_neg_distrib]

/-- Evaluate lists in the quotient by the two families. Here E is evaluated
on the old positions and L, K, C are evaluated at (i,l), (k,j), (k,l)
for two fresh positions k,l. The reversal operator σ includes the sign. -/
theorem generate (a : ι → ι → R) (σ : R →+ R) (D : R →+ S)
    (E : ι → ι → R →+ A) (L K : ι → R →+ A) (C : R →+ A)
    (reverse : ∀ i j, a i j = σ (a j i))
    (cycles : ∀ i, D (row a i) = 0) (zero : ∑ i, row a i = 0)
    (rect : ∀ i j, E i j (a i j) = L i (a i j) + K j (a i j) - C (a i j))
    (first : ∀ i r, D r = 0 → L i r = C r)
    (second : ∀ j r, D r = 0 → K j (σ r) = C (σ r)) :
    ∑ i, ∑ j, E i j (a i j) = 0 := by
  have h₁ : ∑ i, ∑ j, L i (a i j) = 0 := by
    calc
      _ = ∑ i, L i (row a i) := by simp only [row, map_sum]
      _ = ∑ i, C (row a i) := Finset.sum_congr rfl fun i _ => first i _ (cycles i)
      _ = 0 := by rw [← map_sum, zero, map_zero]
  have h₂ : ∑ i, ∑ j, K j (a i j) = 0 := by
    rw [Finset.sum_comm]
    have h : ∀ j, (∑ i, a i j) = σ (row a j) := by
      intro j
      rw [row, map_sum]
      exact Finset.sum_congr rfl fun i _ => reverse i j
    calc
      _ = ∑ j, K j (σ (row a j)) := by simp only [← map_sum, h]
      _ = ∑ j, C (σ (row a j)) := Finset.sum_congr rfl fun j _ => second j _ (cycles j)
      _ = 0 := by rw [← map_sum, ← map_sum, zero, map_zero, map_zero]
  have h₃ : ∑ i, ∑ j, C (a i j) = 0 := by
    -- Collapse the two finite sums before using the total.
    simp only [← map_sum]
    change C (∑ i, row a i) = 0
    rw [zero, map_zero]
  simp only [rect, Finset.sum_sub_distrib, Finset.sum_add_distrib, h₁, h₂, h₃, add_zero, sub_zero]

end Position

#print axioms Scalar.trades
#print axioms Position.total
#print axioms Position.generate

end BeilinsonSoule.Affine

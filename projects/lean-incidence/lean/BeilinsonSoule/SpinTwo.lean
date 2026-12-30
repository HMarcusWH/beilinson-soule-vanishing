module

public import BeilinsonSoule.UnshuffleVolume
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Block

/-!
The split determinant form on two by two matrices. An odd endomorphism
has the matrix and its adjugate in opposite blocks. The word value is the
difference between the upper and lower traces. All statements are uniform
in the entries, the alphabet and the word.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Spin

open Matrix Unshuffle
universe u

abbrev M (F : Type u) := Matrix (Fin 2) (Fin 2) F
abbrev W (F : Type u) := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F

variable {F : Type u} [Field F] {α : Type*}

def det (x : M F) : F := x 0 0 * x 1 1 - x 1 0 * x 0 1

def dot (x y : M F) : F :=
  x 0 0 * y 1 1 + x 1 1 * y 0 0 - x 1 0 * y 0 1 - x 0 1 * y 1 0

def adj (x : M F) : M F := x.trace • (1 : M F) - x

def gen (x : M F) : W F := fromBlocks 0 x (adj x) 0

def gate (F : Type u) [Field F] : W F :=
  fromBlocks (1 : M F) 0 0 (-1 : M F)

theorem anticom (x y : M F) :
    gen x * gen y + gen y * gen x = dot x y • (1 : W F) := by
  have P : x * adj y + y * adj x = dot x y • (1 : M F) := by
    apply Matrix.ext
    simp [Fin.forall_fin_two, adj, Matrix.trace, Matrix.diag,
      mul_apply, Fin.sum_univ_two, Matrix.one_apply, dot]
    all_goals repeat' apply And.intro
    all_goals ring
  have Q : adj x * y + adj y * x = dot x y • (1 : M F) := by
    apply Matrix.ext
    simp [Fin.forall_fin_two, adj, Matrix.trace, Matrix.diag,
      mul_apply, Fin.sum_univ_two, Matrix.one_apply, dot]
    all_goals repeat' apply And.intro
    all_goals ring
  simp only [gen, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add, fromBlocks_add,
    P, Q]
  simpa only [smul_zero, fromBlocks_one] using
    (fromBlocks_smul (dot x y) (1 : M F) (0 : M F) (0 : M F) (1 : M F)).symm

theorem inv (x : M F) (h : det x = 1) : gen x * gen x = 1 := by
  have P : x * adj x = det x • (1 : M F) := by
    apply Matrix.ext
    simp [Fin.forall_fin_two, adj, Matrix.trace, Matrix.diag,
      mul_apply, Fin.sum_univ_two, Matrix.one_apply, det]
    all_goals repeat' apply And.intro
    all_goals ring
  have Q : adj x * x = det x • (1 : M F) := by
    apply Matrix.ext
    simp [Fin.forall_fin_two, adj, Matrix.trace, Matrix.diag,
      mul_apply, Fin.sum_univ_two, Matrix.one_apply, det]
    all_goals repeat' apply And.intro
    all_goals ring
  simp [gen, fromBlocks_multiply, P, Q, h]

theorem flip (x : M F) : gate F * gen x = -(gen x * gate F) := by
  simp [gate, gen, fromBlocks_multiply, fromBlocks_neg]

theorem lowPair (x y : M F) : (gate F * (gen x * gen y)).trace = 0 := by
  simp [gen, gate, fromBlocks_multiply, trace, diag, Fintype.sum_sum_type, Fin.sum_univ_two,
    adj, mul_apply, Matrix.one_apply]
  ring

def prod (s : α → M F) : List α → W F
  | [] => 1
  | i :: w => gen (s i) * prod s w

def value (s : α → M F) (w : List α) : F := (gate F * prod s w).trace

variable (s : α → M F)

theorem concat (u v : List α) : prod s (u ++ v) = prod s u * prod s v := by
  induction u <;> simp [prod, *, mul_assoc]

theorem turn (a : α) (w : List α) : value s (a :: w) = -value s (w ++ [a]) := by
  unfold value
  rw [concat, prod, prod, prod, mul_one, ← mul_assoc, flip, neg_mul, trace_neg,
    mul_assoc, trace_mul_comm (gen _), mul_assoc]

theorem gram : Gram (fun a b => dot (s a) (s b)) (value s) := by
  intro u a b v
  have e : gen (s a) * (gen (s b) * prod s v) + gen (s b) * (gen (s a) * prod s v) =
      dot (s a) (s b) • prod s v := by
    rw [← mul_assoc, ← mul_assoc, ← add_mul, anticom, smul_mul_assoc, one_mul]
  simp only [value, concat, prod, ← trace_add, ← mul_add, e, mul_smul_comm, trace_smul,
    smul_eq_mul]

theorem law [CharZero F] (h : ∀ a, det (s a) = 1) : Law (value s) := by
  refine ⟨turn s, ?_, parity (turn s)⟩
  intro u a v
  simp only [value, concat, prod, mul_one, inv (s a) (h a)]

theorem small [CharZero F] (w : List α) (h : w.length < 2*2) : value s w = 0 := by
  match w with
  | [] => simp [value, prod, gate, trace, diag, Fintype.sum_sum_type]
  | [a] => exact parity (turn s) _ (by rfl)
  | [a,b] => simpa [value, prod] using lowPair (s a) (s b)
  | [a,b,d] => exact parity (turn s) _ (by simp)
  | _ :: _ :: _ :: _ :: t => simp at h; omega

theorem finite : FiniteWord (value s) := by
  let d := fun a => LinearMap.mulLeft F (gen (s a))
  let e := (traceLinearMap _ F F).comp (LinearMap.mulLeft F (gate F))
  have g (w : List α) : WordTests.run d 1 w = prod s w := by
    induction w <;> simp [d, WordTests.run, prod, *]
  exact ⟨W F, inferInstance, inferInstance, inferInstance, d, 1, e,
    fun w => by rw [g]; rfl⟩

end BeilinsonSoule.Spin

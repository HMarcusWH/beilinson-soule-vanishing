import PolarWidth

/-!
Interpolate a homogeneous operator whose chain realization increases rank.
The output rank and chain are given by finite recursion.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.OneCycle

open WeightProof.Polar WeightProof.Cone

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


abbrev Bar (F : Type) [Field F] (d n : ℕ) := Cycle (Single F n) d

def size (x : Bar F d n) := x.val.support.card

theorem size_smul (c : ℚ) (x : Bar F d n) : size (c • x) ≤ size x :=
  Finset.card_le_card Finsupp.support_smul

theorem size_sub (x y : Bar F d n) : size (x-y) ≤ size x + size y := sub_bound x.val y.val

theorem size_push (f : Single F n →* Single F m) (x : Bar F d n) :
    size (pushCycle d f x) ≤ size x := map_bound (Slat.map f) x.val

structure Step (F : Type) [Field F] (d : ℕ) where
  next : ℕ → ℕ
  up : ∀ n, n ≤ next n
  apply : ∀ n, Bar F d n →ₗ[ℚ] Bar F d (next n)
  cost : ℕ
  bound : ∀ n (x : Bar F d n), size (apply n x) ≤ cost * size x

variable (A : Step F d) (w : ℕ)

def rank (A : Step F d) (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k+1 => A.next (rank A n k)

def pad (h : n ≤ m) : Bar F d n →ₗ[ℚ] Bar F d m := pushCycle d (SquareGL.pad F h)

def stepAt (A : Step F d) (w i n : ℕ) : Bar F d n →ₗ[ℚ] Bar F d (A.next n) :=
  if w = i then pad (A.up n) else
  ((2:ℚ)^w - 2^i)⁻¹ • (A.apply n - (2:ℚ)^i • pad (A.up n))

def sweep (A : Step F d) (w n : ℕ) : ∀ k, Bar F d n →ₗ[ℚ] Bar F d (rank A n k)
  | 0 => LinearMap.id
  | k+1 => (stepAt A w (k+1) _).comp (sweep A w n k)

theorem step_bound (i : ℕ) (x : Bar F d n) :
    size (stepAt A w i n x) ≤ (A.cost+1) * size x := by
  have ha : size ((pad (A.up n)) x) ≤ size x := size_push _ x
  rw [stepAt,Nat.add_mul,one_mul]
  split
  · exact ha.trans (Nat.le_add_left _ _)
  rw [LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.smul_apply]
  exact (size_smul _ _).trans ((size_sub _ _).trans
    (Nat.add_le_add (A.bound _ x) ((size_smul _ _).trans ha)))

theorem sweep_bound (k : ℕ) (x : Bar F d n) :
    size (sweep A w n k x) ≤ (A.cost+1)^k * size x := by
  induction k with
  | zero => rw [sweep,pow_zero,one_mul];exact le_rfl
  | succ k ih =>
    change size (stepAt A w (k+1) _ (sweep A w n k x)) ≤ _
    rw [pow_succ',mul_assoc]
    exact (step_bound ..).trans (Nat.mul_le_mul_left _ ih)

variable {V : Type} [AddCommGroup V] [Module ℚ V]
    (E : ∀ n, Bar F d n →ₗ[ℚ] V) (T : V →ₗ[ℚ] V)

def Agrees (A : Step F d) (E : ∀ n, Bar F d n →ₗ[ℚ] V) (T : V →ₗ[ℚ] V) :=
  (∀ n m (u : n ≤ m) x, E m (pad u x) = E n x) ∧
  ∀ n x, E (A.next n) (A.apply n x) = T (E n x)

theorem sweep_eq (h : Agrees A E T) (k : ℕ) (x : Bar F d n) :
    E (rank A n k) (sweep A w n k x) = isolate T w k (E n x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change E (A.next (rank A n k)) (stepAt A w (k+1) _ (sweep A w n k x)) = _
    rw [stepAt,isolate]
    split
    · rw [h.1,ih]
    simp only [LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,
      LinearMap.id_apply,map_smul,map_sub,h.2,h.1,ih]

#print axioms size_smul
#print axioms size_sub
#print axioms size_push
#print axioms step_bound
#print axioms sweep_bound
#print axioms sweep_eq

end WeightProof.OneCycle

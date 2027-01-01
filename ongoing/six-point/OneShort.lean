import OneTarget
import FramePrimitive

/-!
Skip the neutral interpolation step completely. Over infinite
fields the frame argument reduces the Adams window from nd to d.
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


variable (A : Step F d) (w : ℕ)

def omitIndex (w i : ℕ) := if i < w then i else i+1

def short (A : Step F d) (w n : ℕ) : ∀ k, Bar F d n →ₗ[ℚ] Bar F d (rank A n k)
  | 0 => LinearMap.id
  | k+1 => (stepAt A w (omitIndex w (k+1)) _).comp (short A w n k)

theorem short_bound (k : ℕ) (x : Bar F d n) :
    size (short A w n k x) ≤ (A.cost+1)^k * size x := by
  induction k with
  | zero => rw [short,pow_zero,one_mul];exact le_rfl
  | succ k ih =>
    change size (stepAt A w (omitIndex w (k+1)) _ (short A w n k x)) ≤ _
    rw [pow_succ',mul_assoc]
    exact (step_bound ..).trans (Nat.mul_le_mul_left _ ih)

variable {k : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]
    (E : ∀ n, Bar F d n →ₗ[ℚ] V) (T : V →ₗ[ℚ] V)

def slots (w k : ℕ) := if w ≤ k then k-1 else k

theorem short_eq (h : Agrees A E T) (hw : 0 < w) (k : ℕ) (x : Bar F d n) :
    E (rank A n (slots w k)) (short A w n (slots w k) x) = isolate T w k (E n x) := by
  induction k with
  | zero =>
    rw [show slots w 0 = 0 by unfold slots;simp]
    rfl
  | succ k ih =>
    rw [isolate]
    split
    next he =>
      rw [show slots w (k+1) = slots w k by unfold slots;split_ifs <;> omega]
      exact ih
    next he =>
      have h1 : slots w (k+1) = slots w k + 1 := by unfold slots;split_ifs <;> omega
      have h2 : omitIndex w (slots w k+1) = k+1 := by
        unfold omitIndex slots
        split_ifs <;> omega
      rw [h1]
      change E (A.next (rank A n (slots w k))) (stepAt A w (omitIndex w (slots w k+1)) _
        (short A w n (slots w k) x)) = _
      rw [h2,stepAt,ite_eq_right he]
      simp only [LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,
        LinearMap.id_apply,map_smul,map_sub,h.2,h.1,ih]

theorem short_full (h : Agrees A E T) (hw : 0 < w) (hle : w ≤ k) (x : Bar F d n) :
    E (rank A n (k-1)) (short A w n (k-1) x) = isolate T w k (E n x) := by
  have he := short_eq A w E T h hw k x
  rwa [slots,ite_eq_left hle] at he

abbrev smallRank (F : Type) [Field F] (d n : ℕ) :=
  rank (doubling F d) (rank (adamsStep F d) n (d-1)) (d-1)

def small (F : Type) [Field F] (d n w : ℕ) : Bar F d n →ₗ[ℚ] Bar F d (smallRank F d n) :=
  (short (doubling F d) 1 _ (d-1)).comp (short (adamsStep F d) w n (d-1))

theorem small_rank (F : Type) [Field F] (d n : ℕ) :
    smallRank F d n = 2^(d-1)*n^(2^(d-1)) := by
  rw [smallRank,rank_double,rank_adams]

theorem small_size (w : ℕ) (x : Bar F d n) :
    size (small F d n w x) ≤ 6^(d-1)*size x := by
  rw [small,LinearMap.comp_apply,show (6:ℕ) = 2*3 by decide,mul_pow,mul_assoc]
  exact (short_bound ..).trans (Nat.mul_le_mul_left _ (short_bound ..))

theorem small_stable (hw : 0 < w) (hle : w ≤ d) (x : Bar F d n) :
    stable F d _ (small F d n w x) =
      includePrim F d (isolate (Integral.psi F d) w d (projected F d n x)) := by
  have hd := hw.trans_le hle
  rw [small,LinearMap.comp_apply,short_full _ _ _ _ (doubling_agrees F d) (by decide) hd,
    ← short_full _ _ _ _ (adams_agrees F hd) hw hle,projected,LinearMap.comp_apply,
    project_spec hd]
  rfl

#print axioms short_bound
#print axioms short_eq
#print axioms short_full
#print axioms small_rank
#print axioms small_size
#print axioms small_stable

end WeightProof.OneCycle

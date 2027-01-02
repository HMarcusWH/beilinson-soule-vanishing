import OneOperations
import Stages

/-!
A single ordinary cycle as input. The output is specified before asking
whether it is a boundary after padding.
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


abbrev targetRank (F : Type) [Field F] (d n : ℕ) :=
  rank (doubling F d) (rank (adamsStep F d) n (n*d)) d

def target (F : Type) [Field F] (d n w : ℕ) :
    Bar F d n →ₗ[ℚ] Bar F d (targetRank F d n) :=
  (sweep (doubling F d) 1 _ d).comp (sweep (adamsStep F d) w n (n*d))

theorem rank_double (F : Type) [Field F] (d n k : ℕ) :
    rank (doubling F d) n k = 2^k*n := by
  induction k with
  | zero => rw [rank,pow_zero,one_mul]
  | succ k ih =>
    rw [rank,ih,pow_succ',mul_assoc,two_mul]
    rfl

theorem rank_adams (F : Type) [Field F] (d n k : ℕ) :
    rank (adamsStep F d) n k = n^(2^k) := by
  induction k with
  | zero => rw [rank,pow_zero,pow_one]
  | succ k ih =>
    rw [rank,ih,pow_succ,pow_mul,pow_two]
    rfl

theorem target_rank (F : Type) [Field F] (d n : ℕ) :
    targetRank F d n = 2^d*n^(2^(n*d)) := by
  rw [targetRank,rank_double,rank_adams]

theorem target_size (w : ℕ) (x : Bar F d n) :
    size (target F d n w x) ≤ 2^d*3^(n*d)*size x := by
  rw [target,LinearMap.comp_apply,mul_assoc]
  exact (sweep_bound ..).trans (Nat.mul_le_mul_left _ (sweep_bound ..))

theorem target_stable (hd : 0 < d) (w : ℕ) (x : Bar F d n) :
    stable F d _ (target F d n w x) =
      includePrim F d (isolate (Integral.psi F d) w (n*d) (projected F d n x)) := by
  rw [target,LinearMap.comp_apply,sweep_eq _ _ _ _ (doubling_agrees F d),
    ← sweep_eq _ _ _ _ (adams_agrees F hd),projected,LinearMap.comp_apply,project_spec hd]
  rfl

def Dies (x : Bar F d n) : Prop :=
  ∃ (m : ℕ) (u : n ≤ m), push (SquareGL.pad F u) x.val ∈ Boundary _ d

theorem dies_iff (x : Bar F d n) : Dies x ↔ stable F d n x = 0 := by
  rw [stable,LinearMap.comp_apply,full_ker]
  simp only [fwd_cl,cl_zero]
  rfl

theorem target_iff (hd : 0 < d) (w : ℕ) (x : Bar F d n) :
    Dies (target F d n w x) ↔ detect w (MonoidHom.id _) (cl d x) = 0 := by
  rw [dies_iff,target_stable hd,projected_id,detect_exact hd]
  exact ⟨(injective_iff_map_eq_zero _).mp prim_injective _,fun h => by rw [h,map_zero]⟩

theorem vanishes_iff (hd : 0 < d) (w : ℕ) :
    Vanishes F w d ↔ ∀ (n : ℕ) (x : Bar F d n), Dies (target F d n w x) := by
  constructor
  · intro h n x
    rw [target_iff hd,detect_exact hd]
    exact vanish_on h (isolate_image (symbol_bound hd _ _) w)
  intro h
  apply (Submodule.eq_bot_iff _).mpr
  change ∀ ⦃x : K F d⦄, Integral.psi F d x - (2 : ℚ)^w • x = 0 → x = 0
  intro x hx
  apply pick_detects (sub_eq_zero.mp hx)
  obtain ⟨n,y,rfl⟩ := symbol_surjective hd x
  obtain ⟨z,rfl⟩ := cl_surj d y
  exact (target_iff hd w z).mp (h n z)

def Remaining : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k →
    ∀ w d n, 2 ≤ w → 2*w ≤ d →
      ∀ x : Bar (AlgebraicClosure k) d n, Dies (target _ d n w x)

theorem all_iff : BeilinsonSoule ↔ Remaining := by
  constructor
  · intro h k _ _ w d n hw hd
    exact (vanishes_iff (by omega) w).mp (h _ _ _ (by omega) hd) n
  intro h
  apply weights_ge_two_iff.mpr
  intro F inst w d hw hd
  exact (Specialization.closure_iff _ _).mpr
    (fun k _ hk => (vanishes_iff (by omega) w).mpr (fun n => h k hk w d n hw hd)) F

#print axioms rank_double
#print axioms rank_adams
#print axioms target_rank
#print axioms target_size
#print axioms target_stable
#print axioms dies_iff
#print axioms target_iff
#print axioms vanishes_iff
#print axioms all_iff

end WeightProof.OneCycle

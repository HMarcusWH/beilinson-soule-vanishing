import NewtonOutput
import SingleRanks

/-!
An ordinary one-cycle formulation with a quadratic support factor.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Newton

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}

open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

def compact (F : Type) [Field F] (n d w : ℕ) :
    Bar F d n →ₗ[ℚ] Bar F d (cap (n*d) d) :=
  (extractor F (n*d) d w).comp (additive F d n)

theorem compact_size (hn : 2 ≤ n) (w : ℕ) (x : Bar F d n) :
    size (compact F n d w x) ≤ d^2 * size x := by
  rw [compact,LinearMap.comp_apply,pow_two,mul_assoc]
  exact (extractor_size (Nat.mul_le_mul_right d hn) w _).trans
    (Nat.mul_le_mul_left d (additive_size x))

theorem compact_image [Infinite F] (hd : 0 < d) (hn : 2 ≤ n) (w : ℕ) (x : Bar F d n) :
    stable F d (cap (n*d) d) (compact F n d w x) =
      includePrim F d (isolate (Integral.psi F d) w d (projected F d n x)) := by
  obtain ⟨y,hy,he⟩ := additive_primitive hd hn x
  rw [compact,LinearMap.comp_apply,extractor_image hd (Nat.mul_le_mul_right d hn) w hy,he]

theorem compact_iff [Infinite F] (hd : 0 < d) (hn : 2 ≤ n) (w : ℕ) (x : Bar F d n) :
    (compact F n d w x).val ∈ Boundary _ d ↔ detect w (MonoidHom.id _) (cl d x) = 0 := by
  have he (y : Bar F d (cap (n*d) d)) : y.val ∈ Boundary _ d ↔
      stable F d (cap (n*d) d) y = 0 := by
    rw [stable,LinearMap.comp_apply,map_eq_zero_iff _ (stable_inj hd (cap_gt ..)),cl_zero]
  rw [he,compact_image hd hn,projected_id,map_eq_zero_iff _ prim_injective,detect_apply]
  exact (pick_iff (absolute_band hd _)).symm

def Simple : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k →
    ∀ w d, 2 ≤ w → 2*w ≤ d →
      ∀ x : Bar (AlgebraicClosure k) d d, (compact _ d d w x).val ∈ Boundary _ d

theorem simple_iff : BeilinsonSoule ↔ Simple := by
  rw [SingleRanks.simple_iff]
  unfold SingleRanks.Simple Simple
  refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun w => forall_congr' fun d => forall_congr' fun hw =>
    forall_congr' fun hd => forall_congr' fun x => ?_
  rw [small_iff (by omega) (by omega) (by omega),compact_iff (by omega) (by omega)]

def result (w : ℕ) (x : Cycle (SGroup F n) d) : Bar F d (cap (n*d) d) :=
  compact F n d w (pushCycle d (SGroup F n).subtype x)

theorem result_size (hn : 2 ≤ n) (w : ℕ) (x : Cycle (SGroup F n) d) :
    size (result w x) ≤ d^2*x.val.support.card :=
  (compact_size hn w _).trans (Nat.mul_le_mul_left _ (map_bound _ _))

theorem result_iff [Infinite F] (hd : 0 < d) (hn : 2 ≤ n) (w : ℕ)
    (x : Cycle (SGroup F n) d) :
    (result w x).val ∈ Boundary _ d ↔ detect w (SGroup F n).subtype (cl d x) = 0 := by
  rw [result,compact_iff hd hn,← fwd_cl,detect_comp,MonoidHom.id_comp]

def Remaining : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k →
    ∀ w d n m, 2 ≤ w → 2*w ≤ d → n ≤ d →
      ∀ x : Cycle (SGroup (AlgebraicClosure k) n) d, SingleCircuits.Residual w m x →
        (result w x).val ∈ Boundary _ d

theorem all_iff : BeilinsonSoule ↔ Remaining := by
  rw [SingleRanks.all_iff]
  unfold SingleRanks.Remaining Remaining
  refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun w => forall_congr' fun d => forall_congr' fun n =>
    forall_congr' fun m => forall_congr' fun hw => forall_congr' fun hd =>
    forall_congr' fun _ => forall_congr' fun x => forall_congr' fun hx => ?_
  have hr := hx.rank
  rw [SingleRanks.result_iff (by omega) (by omega) (by omega),result_iff (by omega) (by omega)]

#print axioms compact_size
#print axioms compact_image
#print axioms compact_iff
#print axioms simple_iff
#print axioms result_size
#print axioms result_iff
#print axioms all_iff

end WeightProof.Newton

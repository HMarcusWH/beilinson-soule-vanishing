module

public import BeilinsonSoule.PlaneProjection
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
A free group acting on a sum of regular modules. A permutation of pairs
records the integral of a prescribed increment for each free generator.
This gives a left inverse on each summand of the forest boundary.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Plane

open Finset Moving

abbrev Ray (S R : Type*) := FreeGroup S × R
abbrev Row (S R : Type*) := Free (Ray S R)

variable {S R : Type*}

def shift (i : S) (x : Ray S R) : Ray S R :=
  (FreeGroup.of i * x.1,x.2)

def back (i : S) (x : Ray S R) : Ray S R :=
  ((FreeGroup.of i)⁻¹ * x.1,x.2)

theorem shift_back (i : S) (x : Ray S R) : shift i (back i x) = x := by
  simp [shift,back]

theorem back_shift (i : S) (x : Ray S R) : back i (shift i x) = x := by
  simp [shift,back]

def record [DecidableEq S] (k i : S) : Equiv.Perm (Ray S R × Row S R) where
  toFun x := (shift i x.1, x.2 + if i=k then atom x.1 else 0)
  invFun x := (back i x.1, x.2 - if i=k then atom (back i x.1) else 0)
  left_inv x := by simp [back_shift]
  right_inv x := by simp [shift_back]

def walk [DecidableEq S] (k : S) : FreeGroup S →* Equiv.Perm (Ray S R × Row S R) :=
  FreeGroup.lift (record k)

theorem walk_of [DecidableEq S] (k i : S) :
    walk (R:=R) k (FreeGroup.of i) = record k i :=
  FreeGroup.lift_apply_of

theorem walk_fst [DecidableEq S] (k : S) (g : FreeGroup S)
    (x : Ray S R × Row S R) :
    (walk k g x).1 = (g * x.1.1,x.1.2) := by
  induction g using FreeGroup.induction_on generalizing x with
  | one => simp
  | of i => rw [walk_of]; rfl
  | inv_of i _ => rw [map_inv,walk_of]; rfl
  | mul g h hg hh =>
    rw [map_mul,Equiv.Perm.mul_apply,hg,hh]
    simp [mul_assoc]

def recordFrom [DecidableEq S] (k : S) (x : Ray S R) : Row S R :=
  (walk k x.1 ((1,x.2),0)).2

theorem record_step [DecidableEq S] (k i : S) (x : Ray S R) :
    recordFrom k (shift i x) - recordFrom k x = if i=k then atom x else 0 := by
  unfold recordFrom shift
  simp only [map_mul,walk_of,Equiv.Perm.mul_apply]
  change ((walk k x.1 ((1,x.2),0)).2 +
    (if i=k then atom (walk k x.1 ((1,x.2),0)).1 else 0)) -
      (walk k x.1 ((1,x.2),0)).2 = _
  rw [walk_fst]
  simp

def difference (i : S) : Row S R →ₗ[ℚ] Row S R :=
  push (shift i) - LinearMap.id

theorem record_difference [DecidableEq S] (k i : S) (w : Row S R) :
    extend (recordFrom k) (difference i w) = if i=k then w else 0 := by
  have eq : ((extend (recordFrom k)).comp (difference i)) =
      (if i=k then LinearMap.id else 0 : Row S R →ₗ[ℚ] Row S R) := by
    apply checkAtoms
    intro x
    simp only [LinearMap.comp_apply,difference,LinearMap.sub_apply,
      push_atom,LinearMap.id_apply,map_sub,eval_atom,record_step]
    split <;> simp
  change ((extend (recordFrom k)).comp (difference i)) w = _
  rw [eq]
  split <;> simp

theorem forest (s : Finset S) (w : S → Row S R)
    (h : ∑ i ∈ s, difference i (w i) = 0) : ∀ i ∈ s, w i = 0 := by
  classical
  intro i hi
  have m := congrArg (extend (recordFrom i)) h
  simpa only [map_sum,map_zero,record_difference,sum_ite_eq',ite_eq_left hi] using m

variable {B Z : Type*}
    [AddCommGroup B] [Module ℚ B] [AddCommGroup Z] [Module ℚ Z]

/-- Correct a lift before taking group coinvariants. One witness is used
for each free generator, with no bound on its word length. -/
theorem correct (s : Finset S) (b : B) (ρ : B →ₗ[ℚ] Z)
    (f : Z →ₗ[ℚ] Row S R)
    (dB : S → B →ₗ[ℚ] B) (dZ : S → Z →ₗ[ℚ] Z)
    (comp : ∀ b, f (ρ b) = 0)
    (lift : ∀ z, f z = 0 → ∃ t, ρ t = z)
    (nat1 : ∀ i b, ρ (dB i b) = dZ i (ρ b))
    (nat2 : ∀ i z, f (dZ i z) = difference i (f z))
    (z : S → Z) (h : ρ b = ∑ i ∈ s, dZ i (z i)) :
    ∃ t : S → B, ρ (b - ∑ i ∈ s, dB i (t i)) = 0 := by
  classical
  have m := comp b
  rw [h,map_sum] at m
  simp only [nat2] at m
  have e := forest s (fun i => f (z i)) m
  have choose : ∀ i, ∃ t, i ∈ s → ρ t = z i := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨t,ht⟩ := lift (z i) (e i hi)
      exact ⟨t,fun _ => ht⟩
    exact ⟨0,fun h => False.elim (hi h)⟩
  choose t ht using choose
  refine ⟨t,?_⟩
  rw [map_sub,map_sum,h,sub_eq_zero]
  exact sum_congr rfl fun i hi => by rw [nat1,ht i hi]

end BeilinsonSoule.Plane

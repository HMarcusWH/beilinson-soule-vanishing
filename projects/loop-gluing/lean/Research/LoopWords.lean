module

public import Research.RawAssembly
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.Gluing


variable {S A : Type*} [AddCommGroup A] [Module ℚ A]
variable (U : S → A ≃ₗ[ℚ] A)

def step (p : S × Bool) (x : A) :=
  if p.2 then U p.1 x else (U p.1).symm x

def transfer (p : S × Bool) (x : A) :=
  if p.2 then x else -((U p.1).symm x)

theorem signed_change (p : S × Bool) (x : A) :
    U p.1 (transfer U p x) - transfer U p x = step U p x - x := by
  unfold step transfer
  split
  · rfl
  · rw [map_neg,LinearEquiv.apply_symm_apply]
    abel

def walk : List (S × Bool) → A → A
  | [], x => x
  | p :: w, x => walk w (step U p x)

variable [DecidableEq S]

def record : List (S × Bool) → A → S → A
  | [], _, _ => 0
  | p :: w, x, s => (if s = p.1 then transfer U p x else 0) + record w (step U p x) s

variable [Fintype S]

def drift (r : S → A) : A := ∑ s, (U s (r s) - r s)

omit [DecidableEq S] in
theorem drift_add (r q : S → A) :
    drift U (fun s => r s + q s) = drift U r + drift U q := by
  unfold drift
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_add,add_sub_add_comm]

omit [DecidableEq S] in
theorem drift_scale (r : S → A) (c : ℚ) :
    drift U (fun s => c • r s) = c • drift U r := by
  simp [drift,Finset.smul_sum,smul_sub]

theorem single_edge (p : S × Bool) (x : A) :
    drift U (fun s => if s = p.1 then transfer U p x else 0) = step U p x - x := by
  unfold drift
  rw [Finset.sum_eq_single p.1]
  · simp only [ite_true,signed_change]
  · intro j _ hj
    simp [hj]
  · simp

theorem word_telescope (w : List (S × Bool)) (x : A) :
    drift U (record U w x) = walk U w x - x := by
  induction w generalizing x with
  | nil => simp [drift,record,walk]
  | cons p w ih =>
    have hh : record U (p::w) x =
        fun s => (if s = p.1 then transfer U p x else 0) + record U w (step U p x) s := rfl
    rw [hh,drift_add,single_edge,ih,walk]
    abel

omit [DecidableEq S] [Fintype S] in
theorem walk_append (w v : List (S × Bool)) (x : A) :
    walk U (w++v) x = walk U v (walk U w x) := by
  induction w generalizing x with
  | nil => simp [walk]
  | cons p w ih => simp only [List.cons_append,walk,ih]

omit [Fintype S] in
theorem record_append (w v : List (S × Bool)) (x : A) (s : S) :
    record U (w++v) x s = record U w x s + record U v (walk U w x) s := by
  induction w generalizing x with
  | nil => simp [record,walk]
  | cons p w ih => simp only [List.cons_append,record,walk,ih,add_assoc]

theorem loop_record (w : List (S × Bool)) (x : A) (h : walk U w x = x) :
    drift U (record U w x) = 0 := by rw [word_telescope,h,sub_self]

theorem alternate_words (w v : List (S × Bool)) (x : A) (h : walk U w x = walk U v x) :
    drift U (record U w x) = drift U (record U v x) := by rw [word_telescope,word_telescope,h]

omit [DecidableEq S] in
theorem sum_drift {ι : Type*} (I : Finset ι) (r : ι → S → A) :
    drift U (fun s => ∑ i ∈ I, r i s) = ∑ i ∈ I, drift U (r i) := by
  unfold drift
  simp only [map_sum,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

theorem mixed_words {ι : Type*} (I : Finset ι) (w : ι → List (S × Bool))
    (x y : A) (h : ∀ i ∈ I, walk U (w i) x = y) (m : ι → ℚ) :
    drift U (fun s => ∑ i ∈ I, m i • record U (w i) x s) =
      (∑ i ∈ I, m i) • (y - x) := by
  rw [sum_drift U I (fun i s => m i • record U (w i) x s), Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [drift_scale,word_telescope,h i hi]

end BeilinsonSoule.Gluing

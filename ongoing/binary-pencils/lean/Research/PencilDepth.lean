module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace BeilinsonSoule.Pencils

open Module LinearMap Submodule

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable (H : V →ₗ[F] V) (J : Submodule F V)

def stay : ℕ → Submodule F V
  | 0 => J
  | r+1 => J ⊓ (stay r).comap H

theorem stay_0 : stay H J 0 = J := rfl

theorem stay_succ (r : ℕ) :
    stay H J (r+1) = J ⊓ (stay H J r).comap H := rfl

theorem stay_in (r : ℕ) : stay H J r ≤ J := by
  cases r
  · exact le_rfl
  · exact inf_le_left

theorem stay_mono (r : ℕ) : stay H J (r+1) ≤ stay H J r := by
  induction r with
  | zero => exact inf_le_left
  | succ r ih => exact inf_le_inf_left _ (Submodule.comap_mono ih)

theorem stay_test (r : ℕ) (x : V) :
    x ∈ stay H J r ↔ ∀ i ≤ r, (H^[i]) x ∈ J := by
  induction r generalizing x with
  | zero => simp [stay]
  | succ r ih =>
    rw [stay_succ,Submodule.mem_inf,Submodule.mem_comap,ih]
    constructor
    · rintro ⟨hx,h⟩ i hi
      cases i with
      | zero => exact hx
      | succ i =>
        rw [Function.iterate_succ_apply]
        exact h i (Nat.le_of_succ_le_succ hi)
    · intro h
      exact ⟨h 0 (Nat.zero_le _),fun i hi => by
        simpa only [Function.iterate_succ_apply] using h (i+1) (Nat.succ_le_succ hi)⟩

theorem stay_persists {r : ℕ} (h : stay H J (r+1)=stay H J r) :
    stay H J (r+2)=stay H J (r+1) := by
  rw [stay_succ H J (r+1), h]
  exact (stay_succ H J r).symm.trans h

theorem invariant_stay {r : ℕ} (h : stay H J (r+1)=stay H J r) {x : V}
    (hx : x ∈ stay H J r) : H x ∈ stay H J r := by
  rw [← h,stay_succ] at hx
  exact hx.2

theorem orbit_inside (S : Submodule F V) {x : V} (hx : x ∈ S)
    (hi : ∀ y ∈ S, H y ∈ S) (i : ℕ) : (H^[i]) x ∈ S := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact hi _ ih

variable [FiniteDimensional F V]

theorem strict_drop (r : ℕ) (h : stay H J (r+1) ≠ stay H J r) :
    finrank F (stay H J (r+1)) + (r+1) ≤ finrank F J := by
  have hh := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (stay_mono H J r) h)
  induction r with
  | zero =>
    rw [stay_0] at hh
    exact hh
  | succ r ih =>
    have H₀ : stay H J (r+1) ≠ stay H J r := fun E => h (stay_persists H J E)
    have H₁ := ih H₀ (Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (stay_mono H J r) H₀))
    omega

theorem stationary :
    stay H J (finrank F J+1) = stay H J (finrank F J) := by
  by_contra h
  have X := strict_drop H J _ h
  omega

theorem bounded_test (x : V) :
    (∀ i ≤ finrank F J, (H^[i]) x ∈ J) ↔ ∀ i : ℕ, (H^[i]) x ∈ J := by
  constructor
  · intro h i
    have h₀ := (stay_test H J _ x).mpr h
    exact stay_in H J _ (orbit_inside H _ h₀
      (fun _ hz => invariant_stay H J (stationary H J) hz) i)
  · exact fun h i _ => h i

end BeilinsonSoule.Pencils

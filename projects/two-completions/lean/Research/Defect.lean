module

public import Research.Triple
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Abel

/-!
The defect of a forbidden flag. Summing the plane equation at the
exceptional direction removes ambiguity about representatives.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.Defect

open Triple

variable {k : Type} [Field k]

theorem slide (x y H K a b r : k) :
    cross (a+r*x) (b+r*y) H K = cross a b H K + r*cross x y H K := by
  dsimp [cross]; ring

theorem same_test (s t X Y H K d a b r : k)
    (h : offset s t X Y H K = 0) :
    cross (a+r*(s*X-d*H)) (b+r*(t*Y-d*K)) H K = cross a b H K := by
  rw [slide,independence,h,mul_zero,add_zero]

theorem constant (s t X Y H K d a b r : k)
    (nz : H ≠ 0 ∨ K ≠ 0) (h : offset s t X Y H K = 0) :
    (∃ q, a+r*(s*X-d*H) = q*H ∧ b+r*(t*Y-d*K) = q*K) ↔
      (∃ q, a = q*H ∧ b = q*K) := by
  rw [← row_relation _ _ _ _ nz,← row_relation _ _ _ _ nz, same_test _ _ _ _ _ _ _ _ _ _ h]

theorem distinct (s t H K u : k) (hs : s ≠ 0) (ht : t ≠ 0)
    (e : s ≠ t) (hH : H ≠ 0) (hK : K ≠ 0) (hu : u ≠ 0) :
    u*H ≠ 0 ∧ u*K ≠ 0 ∧ cross (u*H) (u*K) (H/s) (K/t) ≠ 0 := by
  refine ⟨mul_ne_zero hu hH,mul_ne_zero hu hK,?_⟩
  have E : cross (u*H) (u*K) (H/s) (K/t) = u*H*K*(s-t)/(s*t) := by
    dsimp [cross]; field_simp
  rw [E]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hu hH) hK)
    (sub_ne_zero.mpr e)) (mul_ne_zero hs ht)

variable {I V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

theorem cancel (S : Finset I) (z : I → ℚ) (w : I → V) (x : V)
    (e : ∀ i ∈ S, w i = x) (h : ∑ i ∈ S, z i = 0) :
    ∑ i ∈ S, z i • w i = 0 := by
  calc
    _ = ∑ i ∈ S, z i • x := Finset.sum_congr rfl fun i hi => by rw [e i hi]
    _ = 0 := by rw [← Finset.sum_smul,h,zero_smul]

theorem center (S : Finset I) (z : I → ℚ) (w : I → V) (x : V)
    (h : ∑ i ∈ S, z i = 0) :
    ∑ i ∈ S, z i • (w i - x) = ∑ i ∈ S, z i • w i := by
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,h,zero_smul,sub_zero]

theorem replace (δ : V →ₗ[ℚ] W) (B : Submodule ℚ V) (e : LinearMap.ker δ ≤ B)
    (a : V) (h : δ a ∈ B.map δ) : a ∈ B := by
  obtain ⟨b,hb,hb'⟩ := h
  have hz : a-b ∈ LinearMap.ker δ := by rw [LinearMap.mem_ker,map_sub,hb',sub_self]
  simpa using B.add_mem (e hz) hb

theorem choices (δ : V →ₗ[ℚ] W) (B : Submodule ℚ V) (e : LinearMap.ker δ ≤ B)
    (a : V) (S : Finset I) (z : I → ℚ) (w : I → W) (x : W)
    (h : ∑ i ∈ S, z i = 0) (rep : δ a = ∑ i ∈ S, z i • w i)
    (good : ∀ i ∈ S, w i - x ∈ B.map δ) : a ∈ B := by
  apply replace δ B e
  rw [rep,← center S z w x h]
  exact Submodule.sum_mem _ (fun i hi => (B.map δ).smul_mem (z i) (good i hi))

theorem second (B : Submodule ℚ V) (source boundary residual : V)
    (step : source ∈ B) (old : residual ∈ B)
    (identify : source = boundary + residual) : boundary ∈ B := by
  rw [identify] at step
  simpa using B.sub_mem step old

theorem other_base (B : Submodule ℚ V) (v w x : V)
    (u : v-x ∈ B) (a : w-x ∈ B) : v-w ∈ B := by
  simpa using B.sub_mem u a

end BeilinsonSoule.Defect

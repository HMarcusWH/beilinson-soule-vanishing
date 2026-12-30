module

public import Research.ProductMarks
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
The scalar in the flag for a pair of lattices changes by a translated
square action. The translation comes from conjugating by a single shear.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.HeckeMarks

open Marks

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
  (ω : V →ₗ[k] V →ₗ[k] k)

theorem composition (halt : ∀ u, ω u u = 0) (e x : V) (r s : k) :
    shear ω e r (shear ω e s x) = shear ω e (r+s) x := by
  simp only [shear,map_add,map_smul,smul_eq_mul,halt,mul_zero,add_zero]
  module

theorem conjugation (e x : V) (g : V →ₗ[k] V) (r : k) :
    shear ω e r (g (shear ω e (-r) x)) =
      g x + r • ((ω e (g x)) • e - (ω e x) • g e) -
        (r^2 * ω e (g e) * ω e x) • e := by
  simp only [shear, map_add, map_smul, smul_eq_mul]
  module

theorem pole (e : V) (φ : V →ₗ[k] k) (v : V) (a b : k)
    (w : V) (h : ω e w = 1) (r : φ w = a) (hv : v = b • e) :
    φ w • e - (ω e w) • v = (a-b) • e := by
  rw [h, r, hv, one_smul, sub_smul]

theorem constant_test (e : V) (h : e ≠ 0) (a b c : k) :
    a • e - b • e - c • e = 0 ↔ c = a-b := by
  rw [← sub_smul, ← sub_smul,smul_eq_zero,sub_eq_zero]
  simp [h,eq_comm]

def shifted (u : V × V) := ω u.1 u.2 - 1

def Match (u v : V × V) : Prop :=
  ∃ a : k, a ≠ 0 ∧ v.1 = a • u.1 ∧ shifted ω v = a^2 * shifted ω u

theorem weight_two (halt : ∀ u, ω u u = 0) {a : k} (unit : a ≠ 0)
    (u v : V × V) (line : v.1 = a • u.1) :
    shifted ω v = a^2 * shifted ω u ↔ first ω u v = a⁻¹ - a := by
  have E : shifted ω v - a^2 * shifted ω u =
      a * (first ω u v - (a⁻¹-a)) := by
    simp only [shifted, first, line, map_smul, LinearMap.smul_apply, smul_eq_mul,
      skew ω halt u.1 u.2]
    linear_combination mul_inv_cancel₀ unit
  rw [← sub_eq_zero,E,mul_eq_zero,sub_eq_zero]
  simp [unit]

theorem criterion (halt : ∀ u, ω u u = 0) (u v : V × V) :
    Match ω u v ↔ ∃ a : k, a ≠ 0 ∧ v.1 = a • u.1 ∧ first ω u v = a⁻¹-a := by
  refine exists_congr fun a => and_congr_right fun h => and_congr_right fun r => ?_
  exact weight_two ω halt h u v r

theorem fixed (halt : ∀ u, ω u u = 0) (u : V × V) (e : V) :
    Match ω (e,0) u ↔ ∃ a : k, a ≠ 0 ∧ u.1 = a • e ∧ ω e u.2 = a⁻¹-a := by
  simp [criterion ω halt, first]

theorem transport (halt : ∀ u, ω u u = 0) {T A : V →ₗ[k] V}
    (iso : ∀ v w, ω (T v) (T w) = ω v w)
    (diff : ∀ v w, ω (T v) (A w) + ω (A v) (T w) = 0)
    (inj : Function.Injective T) (u v : V × V) :
    Match ω (act T A u) (act T A v) ↔ Match ω u v := by
  rw [criterion ω halt,criterion ω halt]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [first_invariant ω iso diff]
  change T v.1 = a • T u.1 ∧ _ ↔ _
  rw [← map_smul,inj.eq_iff]

theorem trans {u v w : V × V} (uv : Match ω u v) (vw : Match ω v w) : Match ω u w := by
  obtain ⟨a,ha,va,av⟩ := uv
  obtain ⟨b,hb,wb,bw⟩ := vw
  exact ⟨b*a,mul_ne_zero hb ha,by rw [wb,va,mul_smul],
    by rw [bw,av,mul_pow,mul_assoc]⟩

theorem realized (v w : V) (h : ω v w = 1) (c : k) :
    shifted ω (v,(c+1) • w) = c := by simp [shifted,h]

end BeilinsonSoule.HeckeMarks

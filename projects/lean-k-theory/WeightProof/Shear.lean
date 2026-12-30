module

public import WeightProof.Local

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof.Modular


open scoped Classical

variable {R : Type} [Ring R] {e : R} {u v : Rˣ}

/-- Endomorphisms from the quotient of a summand into the summand. -/
def Off (e x : R) : Prop := e*x = x ∧ x*e = 0

def diff (u : Rˣ) : R := u.val - 1

theorem square_zero {x y : R} (hx : Off e x) (hy : Off e y) : x*y = 0 :=
  calc x*y = x*(e*y) := congrArg (x*·) hy.1.symm
       _ = 0 := by rw [← mul_assoc, hx.2, zero_mul]

theorem off_add {x y : R} (hx : Off e x) (hy : Off e y) : Off e (x+y) :=
  ⟨by rw [mul_add,hx.1,hy.1], by rw [add_mul,hx.2,hy.2,add_zero]⟩

theorem diff_mul (hu : Off e (diff u)) (hv : Off e (diff v)) :
    diff (u*v) = diff u + diff v := by
  have h := square_zero hu hv
  unfold diff at h ⊢
  rw [sub_mul,mul_sub,mul_one,one_mul] at h
  rw [Units.val_mul]
  rw [sub_eq_iff_eq_add.mp (sub_eq_zero.mp h)]
  abel

theorem diff_inv (hu : Off e (diff u)) : diff u⁻¹ = -diff u := by
  have h : (u : R) * diff u = diff u := by
    have e' := square_zero hu hu
    change ((u : R) - 1) * diff u = 0 at e'
    rw [sub_mul,one_mul] at e'
    exact sub_eq_zero.mp e'
  have e' : (↑(u⁻¹) : R) = 1 - diff u := by
    calc
      _ = (↑(u⁻¹) : R) * ((u:R)*(1-diff u)) := by
        rw [mul_sub,mul_one,h,diff,sub_sub_cancel,mul_one]
      _ = 1 - diff u := by rw [← mul_assoc,Units.inv_mul,one_mul]
  change (↑(u⁻¹) : R) - 1 = _
  rw [e']
  abel

def shear (e : R) : Subgroup Rˣ where
  carrier := {u | Off e (diff u)}
  one_mem' := by simp [Off,diff]
  mul_mem' {u v} hu hv := by
    change Off e (diff (u*v))
    rw [diff_mul (e:=e) hu hv]
    exact off_add hu hv
  inv_mem' {u} hu := by
    change Off e (diff u) at hu
    change Off e (diff u⁻¹)
    rw [diff_inv hu]
    exact ⟨by rw [mul_neg,hu.1], by rw [neg_mul,hu.2,neg_zero]⟩

theorem shear_finite (p : ℕ) [NeZero p] [Module (ZMod p) R] (e : R) :
    LocallyFinite (shear e : Set Rˣ) := by
  intro S h
  have le : Subgroup.closure (↑S : Set Rˣ) ≤ shear e := fun _ hx =>
    Subgroup.mem_closure.mp hx _ h
  let W := Submodule.span (ZMod p) (diff '' (↑S : Set Rˣ))
  have : Module.Finite (ZMod p) W :=
    Module.Finite.of_fg (Submodule.fg_span (S.finite_toSet.image diff))
  have : Finite W := Module.finite_of_finite (ZMod p)
  have he : ∀ u ∈ Subgroup.closure (↑S : Set Rˣ), diff u ∈ W := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem x hx => exact Submodule.subset_span ⟨x,hx,rfl⟩
    | one => simp [diff]
    | mul x y hx hy ix iy =>
      rw [diff_mul (e:=e) (le hx) (le hy)]
      exact W.add_mem ix iy
    | inv x hx ix =>
      rw [diff_inv (e:=e) (le hx)]
      exact W.neg_mem ix
  refine Finite.of_injective (fun u : Subgroup.closure (↑S : Set Rˣ) =>
    (⟨diff u.val,he u.val u.prop⟩ : W)) ?_
  intro a b hab
  exact Subtype.ext (Units.ext (sub_left_inj.mp (congrArg Subtype.val hab)))

theorem inv_comm (hu : e * (u : R) = (u : R) * e) :
    e * (↑(u⁻¹) : R) = (↑(u⁻¹) : R) * e := by
  calc
    _ = (↑(u⁻¹) : R) * ((u : R) * e) * (↑(u⁻¹) : R) := by
      rw [← mul_assoc, Units.inv_mul,one_mul]
    _ = _ := by rw [← hu,mul_assoc,mul_assoc,Units.mul_inv,mul_one]

theorem shear_normal (hu : e * (u : R) = (u : R) * e) (hv : v ∈ shear e) :
    u⁻¹ * v * u ∈ shear e := by
  have h : diff (u⁻¹ * v * u) = (↑(u⁻¹) : R) * diff v * (u : R) := by
    simp only [diff,Units.val_mul,mul_sub,mul_one,sub_mul,Units.inv_mul]
  change Off e (diff v) at hv
  change Off e (diff (u⁻¹ * v * u))
  rw [h]
  exact ⟨by rw [← mul_assoc,← mul_assoc,inv_comm hu,mul_assoc _ e,hv.1],
    by rw [mul_assoc, ← hu,← mul_assoc _ e, mul_assoc _ (diff v),hv.2,mul_zero,zero_mul]⟩

theorem shear_mem (hu : e * (u : R) = (u : R) * e)
    (hv : Off e ((v:R) - (u:R))) : u⁻¹ * v ∈ shear e := by
  have h : diff (u⁻¹ * v) = (↑(u⁻¹) : R) * ((v:R) - (u:R)) := by
    rw [diff,Units.val_mul,mul_sub,Units.inv_mul]
  change Off e (diff (u⁻¹ * v))
  rw [h]
  exact ⟨by rw [← mul_assoc,inv_comm hu,mul_assoc,hv.1],
    by rw [mul_assoc,hv.2,mul_zero]⟩

theorem shear_homology {G : Type} [Group G] (p : ℕ) [NeZero p] [Module (ZMod p) R]
    (e : R) (f g : G →* Rˣ) (hf : ∀ x, e * (f x:R) = (f x:R) * e)
    (hg : ∀ x, Off e ((g x:R) - (f x:R))) (d : ℕ) : fwd d f = fwd d g :=
  locally_finite_homology (shear_finite p e) (fun x => shear_mem (hf x) (hg x))
    (fun x _ h => shear_normal (hf x) h) d

end WeightProof.Modular

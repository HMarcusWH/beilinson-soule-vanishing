module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Edges in the signed graph of affine pentads. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.SymbolFrames

variable {k : Type} [Field k]

def dataFour (u v U V : k) := (U/u, (1-u)/(1-U), (1-V)/(1-v), v/V)

theorem swap_first (u v U V : k)
    (hu : u ≠ 0) (hv : v ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (hv' : 1-v ≠ 0) (hU' : 1-U ≠ 0) :
    dataFour u⁻¹ v⁻¹ U⁻¹ V⁻¹ =
      ((U/u)⁻¹,(U/u)*((1-u)/(1-U)),((1-V)/(1-v))*(v/V),(v/V)⁻¹) := by
  have g : 1-U⁻¹ = -(1-U)/U := by field_simp; ring
  have f : 1-v⁻¹ = -(1-v)/v := by field_simp; ring
  dsimp [dataFour]
  rw [g,f]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp <;> field_simp <;> ring

theorem swap_third (u v U V : k)
    (hu : u ≠ 0) (hv : v ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (hU' : 1-U ≠ 0) (hd : u-v ≠ 0) :
    dataFour u⁻¹ (v/u) U⁻¹ (V/U) =
      ((U/u)⁻¹,(U/u)*((1-u)/(1-U)),((U-V)/(u-v))/(U/u),(U/u)*(v/V)) := by
  have g : 1-U⁻¹ = -(1-U)/U := by field_simp; ring
  have f : 1-v/u = (u-v)/u := by field_simp
  dsimp [dataFour]
  rw [g,f]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp <;> field_simp
  ring

theorem product (u v U V : k) :
    (U/u)*((1-u)/(1-U))*((1-V)/(1-v))*(v/V) =
      (v*(1-u)/(u*(1-v))) / (V*(1-U)/(U*(1-V))) := by
  simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem recover (u U : k) (hu : u ≠ 0) (hU : 1-U ≠ 0) (hd : U-u ≠ 0) :
    ((1-u)/(1-U)-1)/(U/u*((1-u)/(1-U))-1) = u := by
  have h : U/u*((1-u)/(1-U))-1 = (U-u)/(u*(1-U)) := by field_simp; ring
  rw [h]
  field_simp
  ring

variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem square_edge (B : Submodule ℚ V) (x y z : V)
    (hx : x ∈ B) (hy : y ∈ B) (h : x+y-(1/2 : ℚ) • z ∈ B) : z ∈ B := by
  have e := B.smul_mem (2:ℚ) (B.sub_mem (B.add_mem hx hy) h)
  rwa [show (2:ℚ) • (x+y-(x+y-(1/2 : ℚ) • z)) = z by module] at e

theorem edge (B : Submodule ℚ V) (x y a b : V) (hx : x-a ∈ B)
    (hy : y-b ∈ B) (h : a+b ∈ B) : x+y ∈ B := by
  convert B.add_mem (B.add_mem hx hy) h using 1
  abel

theorem odd_loop (B : Submodule ℚ V) (x : V) (h : x+x ∈ B) : x ∈ B := by
  have e := B.smul_mem (1/2:ℚ) h
  rwa [show (1/2:ℚ) • (x+x) = x by module] at e

end BeilinsonSoule.SymbolFrames

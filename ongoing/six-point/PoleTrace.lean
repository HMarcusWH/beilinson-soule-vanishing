import PoleShiftMark

/-!
The rational-function representation and its two commuting lifts meet the transgression test.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pole

open WeightProof.Socket WeightProof.Pass
variable {F : Type} [Field F]


open PolyRep Stable
open Matrix Polynomial WeightProof.Integral WeightProof.Polar

variable {m : ℕ}


open WeightProof.Grid

def kernelMap (F : Type) [Field F] (m : ℕ) :
    Single F m →* (collapse F (Full F m)).ker :=
  (constants (residuePort F m)).comp (convertGL F m)

theorem kernel_val (g : Single F m) :
    (kernelMap F m g).val = block F (Full F m) (singleAction F m g) := rfl

variable [NeZero m]

def tunnel (F : Type) [Field F] (m : ℕ) [NeZero m] :
    Source F m →* Out F (Full F m) :=
  (gamma F (Fin (m+m))).comp (tandem F m)

theorem tunnel_window :
    Window (collapse F (Full F m)) (tunnel F m) (time F)
      ((block _ _).comp (constantUnit F m))
      ((block _ _).comp (after F m)) (block _ _ (shiftUnit F m)) where
  start := gamma_spec shift_mark
  side g := by
    refine gamma_spec ?_
    rw [corrected_base,const_apply]
    exact coefficient_mark _
  turn g := by
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,← map_mul,← map_mul,after_shift]

theorem tunnel_trace :
    Trace (collapse F (Full F m)) (tunnel F m) (time F) (kernelMap F m) := by
  refine trace_of_commute tunnel_window ?_ ?_
  · intro g h
    rw [kernel_val,MonoidHom.comp_apply]
    exact (after_commute _ _).map _
  · intro g
    rw [kernel_val,MonoidHom.comp_apply,MonoidHom.comp_apply,← map_mul,after_split]

theorem tunnel_zero {d : ℕ} (hd : 0 < d) (x : Prim (Single F m) d)
    (hx : fwd (d+1) (tandem F m)
      (cross (show 1+d=d+1 by omega) (loop (time F)) x.val) = 0) :
    fwd d (kernelMap F m) x.val = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro l
  obtain ⟨B,hB⟩ := index_form hd l
  have he := hB tunnel_trace (time_not_one F) x
  rw [← he,tunnel,← fwd_fwd,hx,map_zero,map_zero]

#print axioms kernel_val
#print axioms tunnel_window
#print axioms tunnel_trace
#print axioms tunnel_zero

end WeightProof.Pole

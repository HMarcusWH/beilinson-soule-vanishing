module

public import Research.GridBoxes

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BeilinsonSoule.Grids

open Finset Submodule

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℚ V]
/-- All edge values are independent. Changing a cut isolates one rectangle. -/
theorem four_cuts (ab ac ad ar axs bc bd br bs cd cr cs dr ds rs : G) :
    (ab+ac+axs+bd+br+cd+cr+ds+rs) + (ab+ac+ar+bd+bs+cd+cs+dr+rs) -
    (ab+ad+axs+bc+br+cd+cs+dr+rs) - (ab+ad+ar+bc+bs+cd+cr+ds+rs) =
    (ac+bd-ad-bc)+(ac+bd-ad-bc) := by
  abel

theorem half_double (x : V) : (2:ℚ)⁻¹ • (x+x) = x := by
  have H : x+x=(2:ℚ) • x := (two_smul ℚ x).symm
  rw [H, inv_smul_smul₀ (by decide : (2:ℚ) ≠ 0)]

theorem extract_rectangle (S : Submodule ℚ V) (ab ac ad ar axs bc bd br bs cd cr cs dr ds rs : V)
    (h₁ : (ab+ac+axs+bd+br+cd+cr+ds+rs) - (ab+ad+axs+bc+br+cd+cs+dr+rs) ∈ S)
    (h₂ : (ab+ac+ar+bd+bs+cd+cs+dr+rs) - (ab+ad+ar+bc+bs+cd+cr+ds+rs) ∈ S) :
    ac+bd-ad-bc ∈ S := by
  have H := S.add_mem h₁ h₂
  rw [show ∀ x y z w : V, x-y+(z-w)=x+z-y-w by intros; abel,
     four_cuts] at H
  simpa only [half_double] using S.smul_mem (2:ℚ)⁻¹ H

theorem edge_average (ab ac ad ar axs bc bd br bs cd cr cs dr ds rs : G) :
    (ad+ar+axs+bd+br+bs+cd+cr+cs) +
    (ac+ar+axs+bc+br+bs+cd+dr+ds) +
    (ac+ad+axs+bc+bd+bs+cr+dr+rs) +
    (ac+ad+ar+bc+bd+br+cs+ds+rs) +
    (ab+ar+axs+bc+bd+cr+cs+dr+ds) +
    (ab+ad+axs+bc+br+cd+cs+dr+rs) +
    (ab+ad+ar+bc+bs+cd+cr+ds+rs) +
    (ab+ac+axs+bd+br+cd+cr+ds+rs) +
    (ab+ac+ar+bd+bs+cd+cs+dr+rs) +
    (ab+ac+ad+br+bs+cr+cs+dr+ds) =
    6 • (ab+ac+ad+ar+axs+bc+bd+br+bs+cd+cr+cs+dr+ds+rs) := by
  abel

end BeilinsonSoule.Grids

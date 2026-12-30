module

public import BeilinsonSoule.MovingCommon
public import BeilinsonSoule.LineGroup

/-!
The actual projective line over an arbitrary field. The equations
defining a simultaneous lift are invariant under precisely the
specified actions. No vanishing assumption enters the comparison.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Moving

open Farey
variable (F : Type) [Field F]

def AffineTest := CommonLift (affines F) (inversion F) (Option F)

theorem projective_common :
    AffineTest F ↔
      ∀ z, D5 z ∈ rows (projectivities F) (Option F) →
        ∃ r ∈ identified (projectivities F) (Option F), ∃ y, r + D6 y = z :=
  common_fixed none affine_fix inversion_sq generate

theorem projective_terminal :
    AffineTest F ↔
      ∀ w ∈ rows (projectivities F) (Option F), D4 w ∈ alt3 (Option F) →
        packet (1 : projectivities F) w ∈
          generatedMenu (insert (inversion F) (affines F)) (Option F) :=
  common_terminal none affine_fix inversion_sq generate

theorem projective_all :
    AffineTest F ↔
      ∀ w ∈ rows (projectivities F) (Option F), D4 w ∈ alt3 (Option F) →
        packet (1 : projectivities F) w ∈ allAlt (projectivities F) (Option F) := by
  rw [projective_terminal]
  exact ⟨fun h w hw he => (terminal_generators none generate he).mpr (h w hw he),
    fun h w hw he => (terminal_generators none generate he).mp (h w hw he)⟩

end BeilinsonSoule.Moving

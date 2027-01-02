import PlaneBase
import PlaneShear
import PolarBlock

/-!
Duality preserves the block-diagonal retract of a point stabilizer. On the diagonal subgroup it acts by inversion.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Plane

open WeightProof.Frame WeightProof.Rays WeightProof.Polar WeightProof.Integral Matrix

variable {F : Type} [Field F] {v w : Vec F 3} {d q : ℕ}

variable {A C X Y Z : Mark F} {L J : List (Mark F)} {g t : Single F 3}

def dual (F : Type) [Field F] : Single F 3 →* Single F 3 where
  toFun g := ⟨(g⁻¹).valᵀ,g.valᵀ,by rw [← transpose_mul,Units.mul_inv,transpose_one],
    by rw [← transpose_mul,Units.inv_mul,transpose_one]⟩
  map_one' := Units.ext (by
    change ((1 : Single F 3)⁻¹).valᵀ = (1 : Mat F 3)
    rw [inv_one,Units.val_one,transpose_one])
  map_mul' x y := Units.ext (by
    change ((x*y)⁻¹).valᵀ = (x⁻¹).valᵀ * (y⁻¹).valᵀ
    rw [_root_.mul_inv_rev,Units.val_mul,transpose_mul])

theorem dual_dual (F : Type) [Field F] : (dual F).comp (dual F) = MonoidHom.id _ :=
  MonoidHom.ext fun g => Units.ext (transpose_transpose g.val)

abbrev pointGroup (F : Type) [Field F] := fixers (space F) [pole F 2]
abbrev pairGroup (F : Type) [Field F] := fixers (space F) [pole F 2,pole F 1]
abbrev diagGroup (F : Type) [Field F] := fixers (space F) (tri F)

def levi (F : Type) [Field F] := pointGroup F ⊓ (pointGroup F).comap (dual F)

theorem levi_stable (F : Type) [Field F] : StableUnder (levi F) (dual F) := by
  intro g h
  refine ⟨h.2,?_⟩
  change (dual F).comp (dual F) g ∈ pointGroup F
  rw [dual_dual]
  exact h.1

theorem point_iff (g : Single F 3) : g ∈ pointGroup F ↔ ∀ j, (2 : Fin 3) ≠ j → g.val 2 j = 0 := by
  change [turn g (pole F 2)] = [pole F 2] ↔ _
  rw [List.singleton_inj,pole_iff]

theorem levi_iff (g : Single F 3) : g ∈ levi F ↔
    (∀ j, (2 : Fin 3) ≠ j → g.val 2 j = 0) ∧ (∀ j, (2 : Fin 3) ≠ j → g.val j 2 = 0) := by
  change g ∈ pointGroup F ∧ dual F g ∈ pointGroup F ↔ _
  rw [← inv_mem_iff (G := Single F 3) (H := pointGroup F) (x := dual F g),point_iff,point_iff]
  rfl

theorem pair_iff (g : Single F 3) : g ∈ pairGroup F ↔
    (∀ j, (2 : Fin 3) ≠ j → g.val 2 j = 0) ∧ (∀ j, (1 : Fin 3) ≠ j → g.val 1 j = 0) := by
  change [turn g (pole F 2),turn g (pole F 1)] = [pole F 2,pole F 1] ↔ _
  simp [pole_iff]

theorem diag_iff (g : Single F 3) : g ∈ diagGroup F ↔ Torus.OnAxis g := by
  change [turn g (pole F 2),turn g (pole F 1),turn g (pole F 0)] =
    [pole F 2,pole F 1,pole F 0] ↔ _
  simp only [List.cons.injEq,and_true,pole_iff]
  constructor
  · intro h i
    fin_cases i
    · exact h.2.2
    · exact h.2.1
    exact h.1
  intro h
  exact ⟨h _,h _,h _⟩

theorem diag_le (F : Type) [Field F] : diagGroup F ≤ levi F := by
  intro z hz
  have hh := (diag_iff _).mp hz
  exact (levi_iff z).mpr ⟨hh _,fun i hi => hh _ _ (Ne.symm hi)⟩

theorem diag_pair (F : Type) [Field F] : diagGroup F ≤ pairGroup F := by
  intro z hz
  have hh := (diag_iff _).mp hz
  exact (pair_iff z).mpr ⟨hh _,hh _⟩

theorem diag_comm (a b : diagGroup F) : a*b = b*a :=
  Subtype.ext (Torus.axis_comm ((diag_iff _).mp a.prop) ((diag_iff _).mp b.prop))

theorem dual_diag (g : Single F 3) (hg : g ∈ diagGroup F) : dual F g = g⁻¹ := by
  have hi := Torus.axis_inv ((diag_iff _).mp hg)
  apply Units.ext
  change (g⁻¹).valᵀ = (g⁻¹).val
  ext i j
  rw [transpose_apply]
  by_cases h : i = j
  · rw [h]
  rw [hi _ _ h,hi _ _ (Ne.symm h)]

theorem point_upper (F : Type) [Field F] :
    Preserves (n := 2) (m := 1) (pointGroup F).subtype := by
  intro a i j
  have h := (point_iff _).mp a.prop
  fin_cases i
  exact h (j.castAdd 1) (by fin_cases j <;> decide)

theorem point_retract (F : Type) [Field F] : Retracts (levi F) (pointGroup F) := by
  have h := preserved_upper (point_upper F)
  refine internal_retract (Flag.cut_preserves h 1) (fun _ hz => hz.1) ?_ ?_
  · intro a
    have hh := (point_iff _).mp a.prop
    rw [levi_iff]
    constructor <;> intro i hi <;> rw [Flag.erased h 1] <;> fin_cases i <;>
      first | contradiction | rfl | exact hh 0 (by decide) | exact hh 1 (by decide)
  intro z hz
  obtain ⟨hr,hc⟩ := (levi_iff _).mp hz
  ext i j
  rw [Flag.cut_left,Flag.cut_right]
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (hr 0 (by decide)).symm
    | exact (hr 1 (by decide)).symm
    | exact hc 0 (by decide)
    | exact hc 1 (by decide)

#print axioms dual_dual
#print axioms levi_stable
#print axioms point_iff
#print axioms levi_iff
#print axioms pair_iff
#print axioms diag_iff
#print axioms diag_le
#print axioms diag_pair
#print axioms diag_comm
#print axioms dual_diag
#print axioms point_upper
#print axioms point_retract

end WeightProof.Plane

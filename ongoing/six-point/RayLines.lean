import FrameAxes

/-!
Use actual one-dimensional subspaces for projective labels. The admissibility condition requires distinct lines.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Rays

open WeightProof.Frame WeightProof.Polar WeightProof.Integral Matrix

variable {F : Type} [Field F] {n : ℕ} {v w : Vec F n} {k d : ℕ}

abbrev Lines (F : Type) (n : ℕ) := Set (Vec F n)

def lineOf (v : Vec F n) : Lines F n := Set.range fun c : F => c • v

def Point (A : Lines F n) : Prop := ∃ v, v ≠ 0 ∧ lineOf v = A

def turn (g : Single F n) (A : Lines F n) : Lines F n := rowAct g '' A

theorem turn_unit (A : Lines F n) : turn 1 A = A := by
  rw [turn,show rowAct (1 : Single F n) = id from funext row_one,Set.image_id]

theorem turn_mul (g h : Single F n) (A : Lines F n) :
    turn (g*h) A = turn h (turn g A) := by
  rw [turn,turn,turn,Set.image_image]
  exact congrArg (· '' A) (funext fun x => row_mul g h x)

theorem turn_inj (g : Single F n) : Function.Injective (turn g) :=
  Function.LeftInverse.injective (g := turn g⁻¹) fun A => by
    rw [← turn_mul,mul_inv_cancel,turn_unit]

theorem turn_line (g : Single F n) (v : Vec F n) :
    turn g (lineOf v) = lineOf (rowAct g v) := by
  rw [turn,lineOf,lineOf,← Set.range_comp]
  refine congrArg Set.range (funext fun c => ?_)
  exact map_smul g.val.vecMulLinear c v

theorem turn_point (g : Single F n) {A : Lines F n} (h : Point A) : Point (turn g A) := by
  obtain ⟨v,hv,rfl⟩ := h
  have he : rowAct g v ≠ 0 := by
    intro ht
    apply hv
    exact row_inj g (ht.trans (map_zero g.val.vecMulLinear).symm)
  exact ⟨_,he,(turn_line g v).symm⟩

theorem line_smul {c : F} (hc : c ≠ 0) (v : Vec F n) : lineOf (c • v) = lineOf v := by
  ext w
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b*c,mul_smul ..⟩
  rintro ⟨b,rfl⟩
  exact ⟨b/c,by simp only [smul_smul,div_mul_cancel₀ _ hc]⟩

theorem line_factor (he : lineOf v = lineOf w) : ∃ c : F, c • w = v := by
  have hh : v ∈ lineOf w := by rw [← he];exact ⟨1,one_smul _ _⟩
  exact hh

def Admissible (L : List (Lines F n)) := L.Nodup ∧ ∀ A ∈ L, Point A

theorem admissible_perm {K L : List (Lines F n)} (hp : K.Perm L) (hl : Admissible L) :
    Admissible K :=
  ⟨hp.nodup_iff.mpr hl.1,fun A h => hl.2 A (hp.mem_iff.mp h)⟩

#print axioms turn_unit
#print axioms turn_mul
#print axioms turn_inj
#print axioms turn_line
#print axioms turn_point
#print axioms line_smul
#print axioms line_factor
#print axioms admissible_perm

end WeightProof.Rays

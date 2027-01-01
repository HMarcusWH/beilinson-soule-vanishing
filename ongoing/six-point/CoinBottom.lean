import CoinDefect

/-!
In edge degree zero the obstruction is an invariant homogeneous group cochain.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.LinearBar

variable {M N G H : Type} [CommMonoid M] [CommMonoid N] [CommGroup G] [CommGroup H]
    {p q d j : ℕ}


variable {ι : M →* G}

variable {f g : RowForm G M} {K : List G} {L : List M}

def floorForm (M : Type) (b : List G → ℚ) (K : List G) : List M → ℚ
  | [] => b K
  | _::_ => 0

omit [CommGroup G] in
theorem floor_shape (M : Type) {b : List G → ℚ} (hs : Strict b j) :
    Shape (floorForm M b) j 0 := by
  constructor
  · intro K hk
    ext L
    cases L with
    | nil => exact hs _ hk
    | cons => rfl
  · intro K L hl
    cases L with
    | nil => exact (hl rfl).elim
    | cons => rfl

omit [CommGroup G] in
theorem floor_normal (M : Type) [CommMonoid M] (b : List G → ℚ) :
    Normal (floorForm M b) := by
  intro K L hl
  cases L with
  | nil => simp at hl
  | cons => rfl

theorem floor_closed (ι : M →* G) {b : List G → ℚ} (hs : Strict b j)
    (hi : ∀ a K, b (times a K) = b K) : step ι (floorForm M b) = 0 := by
  ext K L
  cases L with
  | nil => rfl
  | cons x L =>
    cases L with
    | nil =>
      rw [step,rest]
      exact sub_eq_zero.mpr (hi (ι x) K)
    | cons => exact (step_shape ι (floor_shape M hs)).2 _ _ (by simp)

theorem base_scale (ht : Fraction ι) (h1 : faces f = 0) (h2 : step ι f = 0)
    (hs : Shape f (j+1) 0) :
    ∃ b, Normal b ∧ Shape b j 0 ∧ step ι b = 0 ∧ faces b = flaw j f := by
  have h0 : faces (fun K => f K []) = 0 := by
    ext K
    rw [← at_list,h1]
    rfl
  have h3 : Strict (fun K => f K []) (j+1) := fun K hk =>
    congrFun (hs.1 _ hk) []
  obtain ⟨b,hb,hi,he⟩ := scale_group h3 (times_inv ht h2) h0
  refine ⟨floorForm M b,floor_normal _ _,floor_shape M hb,floor_closed _ hb hi,?_⟩
  ext K L
  cases L with
  | nil =>
    rw [at_list]
    exact he K
  | cons x L =>
    rw [(face_shape (floor_shape M hb)).2 _ _ (by simp), (flaw_shape j hs).2 _ _ (by simp)]

#print axioms floor_shape
#print axioms floor_normal
#print axioms floor_closed
#print axioms base_scale

end WeightProof.LinearBar

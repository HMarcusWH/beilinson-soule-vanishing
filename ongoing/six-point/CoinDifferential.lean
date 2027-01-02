import CoinMerge

/-!
The monoid bar with auxiliary marks translated by the first face.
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

abbrev RowForm (G M : Type) := List G → List M → ℚ

def turn (ι : M →* G) (x : M) (K : List G) := K.map (ι x * ·)

theorem turn_mul (ι : M →* G) (x y : M) (K : List G) :
    turn ι (x*y) K = turn ι y (turn ι x K) := by
  simp [turn,List.map_map,Function.comp_def,mul_left_comm,mul_assoc]

def step (ι : M →* G) (f : RowForm G M) (K : List G) : List M → ℚ
  | [] => 0
  | x::L => f (turn ι x K) L - rest (f K) x L

variable {f g : RowForm G M} {K : List G} {L : List M}

theorem rest_step (ι : M →* G) (f : RowForm G M) (K : List G) (x : M) (L : List M) :
    rest (step ι f K) x L = step ι f (turn ι x K) L := by
  cases L with
  | nil => rfl
  | cons y L =>
    rw [rest,step,step]
    change f (turn ι (x*y) K) L - rest (f K) (x*y) L -
        rest (fun S => f (turn ι x K) S - rest (f K) x S) y L = _
    rw [rest_sub,rest_mul,turn_mul]
    abel

theorem step_step (ι : M →* G) (f : RowForm G M) : step ι (step ι f) = 0 := by
  ext K L
  cases L with
  | nil => rfl
  | cons x L => rw [step,rest_step,sub_self];rfl

theorem step_sub (ι : M →* G) (f g : RowForm G M) :
    step ι (f-g) = step ι f - step ι g := by
  ext K L
  cases L with
  | nil => exact (sub_self (0:ℚ)).symm
  | cons x L =>
    simp only [step,Pi.sub_apply]
    change _ - rest (fun S => f K S - g K S) x L = _
    rw [rest_sub]
    abel

def Normal (f : RowForm G M) := ∀ K, Clean (f K)

def Shape (f : RowForm G M) (j p : ℕ) :=
  Strict f j ∧ ∀ K, Strict (f K) p

theorem step_normal (ι : M →* G) (hf : Normal f) : Normal (step ι f) := by
  intro K L hl
  cases L with
  | nil => simp at hl
  | cons x L =>
    rw [step]
    rcases List.mem_cons.mp hl with rfl|hs
    · have he : (fun T => f K (1::T)) = fun _ => 0 :=
        funext fun _ => hf _ _ (by simp)
      have ht : turn ι 1 K = K := by simp [turn]
      rw [ht]
      cases L with
      | nil => rw [rest,sub_self]
      | cons y L => rw [rest,he,rest_null,one_mul,sub_zero,sub_self]
    rw [rest_clean (hf K) _ hs,hf _ _ hs,sub_zero]

theorem step_shape (ι : M →* G) (hf : Shape f j p) : Shape (step ι f) j (p+1) := by
  constructor
  · intro K hk
    ext L
    cases L with
    | nil => rfl
    | cons x L =>
      rw [step,hf.1 K hk,hf.1 _ (by simpa [turn] using hk)]
      exact sub_eq_zero.mpr (rest_null x L).symm
  intro K L hl
  cases L with
  | nil => rfl
  | cons x L =>
    have hh : L.length ≠ p := by simpa using hl
    have hu := rest_congr (f := f K) (g := fun _ => 0) x L
      (fun S hs => hf.2 K S (hs ▸ hh))
    rw [step,hu,rest_null,hf.2 _ _ hh,sub_zero]

#print axioms turn_mul
#print axioms rest_step
#print axioms step_step
#print axioms step_sub
#print axioms step_normal
#print axioms step_shape

end WeightProof.LinearBar

import CoinGroup

/-!
The defect of scaling commutes with both differentials.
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

def flaw (d : ℕ) (f : RowForm G M) (K : List G) (L : List M) :=
  f (K.map (twice G)) (L.map (twice M)) - (2:ℚ)^d * f K L

theorem flaw_shape (d : ℕ) (h : Shape f j p) : Shape (flaw d f) j p := by
  constructor
  · intro K hk
    ext L
    rw [flaw,h.1 _ (by simpa using hk),h.1 K hk]
    simp
  intro K L hl
  rw [flaw,h.2 _ _ (by simpa using hl),h.2 _ L hl,mul_zero,sub_zero]

theorem flaw_normal (d : ℕ) (h : Normal f) : Normal (flaw d f) := by
  intro K L hl
  have he : 1 ∈ L.map (twice M) := by simpa using List.mem_map_of_mem (f := twice M) hl
  rw [flaw,h _ _ he,h _ _ hl,mul_zero,sub_zero]

theorem flaw_faces (d : ℕ) (f : RowForm G M) : faces (flaw d f) = flaw d (faces f) := by
  ext K L
  have he (h : List G → ℚ) :
      faces (fun J => (2:ℚ)^d * h J) K = (2:ℚ)^d * faces h K :=
    (faces_map (AddMonoidHom.mulLeft ((2:ℚ)^d)) h K).symm
  simp only [at_list,flaw,faces_list,faces_sub]
  rw [he]

theorem turn_twice (ι : M →* G) (x : M) (K : List G) :
    (turn ι x K).map (twice G) = turn ι (twice M x) (K.map (twice G)) := by
  simp [turn,twice,List.map_map,Function.comp_def,mul_mul_mul_comm]

theorem flaw_step (ι : M →* G) (d : ℕ) (f : RowForm G M) :
    step ι (flaw d f) = flaw d (step ι f) := by
  ext K L
  cases L with
  | nil => simp [flaw,step]
  | cons x L =>
    have he (h : List M → ℚ) :
        rest (fun S => (2:ℚ)^d * h S) x L = (2:ℚ)^d * rest h x L :=
      (rest_map (AddMonoidHom.mulLeft ((2:ℚ)^d)) h x L).symm
    rw [step,flaw,flaw,turn_twice,List.map_cons,step,rest_list]
    unfold flaw
    rw [rest_sub,he,step]
    ring

#print axioms flaw_shape
#print axioms flaw_normal
#print axioms flaw_faces
#print axioms turn_twice
#print axioms flaw_step

end WeightProof.LinearBar

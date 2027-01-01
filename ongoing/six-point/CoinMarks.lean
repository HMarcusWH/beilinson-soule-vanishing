import CoinDifferential

/-!
The deletion of a translated mark commutes with the monoid differential.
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

omit [CommMonoid M] [CommGroup G] in
theorem at_list (f : RowForm G M) (K : List G) (L : List M) :
    faces f K L = faces (fun J => f J L) K := by
  induction K generalizing f with
  | nil => rfl
  | cons a K ih =>
    rw [faces,Pi.sub_apply,faces,ih]

omit [CommGroup G] in
theorem at_rest (f : RowForm G M) (K : List G) (x : M) (L : List M) :
    rest (faces f K) x L = faces (fun J => rest (f J) x L) K := by
  induction K generalizing f with
  | nil => exact rest_null x L
  | cons a K ih =>
    rw [faces,faces]
    change rest (fun S => f K S - faces (fun T => f (a::T)) K S) x L = _
    rw [rest_sub,ih]

theorem step_faces (ι : M →* G) (f : RowForm G M) :
    step ι (faces f) = faces (step ι f) := by
  ext K L
  rw [at_list]
  cases L with
  | nil => exact (faces_zero fun _ _ _ => rfl).symm
  | cons x L =>
    simp only [step,at_list,at_rest,turn,faces_list,faces_sub]

omit [CommGroup G] in
theorem face_normal (h : Normal f) : Normal (faces f) := by
  intro K L hl
  rw [at_list]
  exact faces_zero fun J _ _ => h J _ hl

omit [CommGroup G] [CommMonoid M] in
theorem face_shape (hf : Shape f j p) : Shape (faces f) (j+1) p := by
  constructor
  · intro K hk
    exact faces_zero fun J _ hJ => hf.1 J (by omega)
  intro K L hl
  rw [at_list]
  exact faces_zero fun J _ _ => hf.2 J L hl

def peel (f : RowForm G M) (K : List G) := f (1::K)

omit [CommMonoid M] in
theorem peel_closed (h : faces f = 0) : faces (peel f) = f := by
  ext K : 1
  have he := congrFun h (1::K)
  rw [faces] at he
  exact (sub_eq_zero.mp he).symm

theorem peel_normal (h : Normal f) : Normal (peel f) := fun K => h (1::K)
omit [CommMonoid M] in
theorem peel_shape (h : Shape f (j+1) p) : Shape (peel f) j p := by
  refine ⟨fun K hk => h.1 _ (by simpa using hk),fun K => h.2 _⟩

#print axioms at_list
#print axioms at_rest
#print axioms step_faces
#print axioms face_normal
#print axioms face_shape
#print axioms peel_closed
#print axioms peel_normal
#print axioms peel_shape

end WeightProof.LinearBar

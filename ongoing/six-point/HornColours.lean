import CofactorFaces

/-!
Each normalized face change lies in every signed basis stabilizer except possibly one.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Horn

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


open WeightProof.ConfigK

variable {a b : ListAt F n (d+1)}

def panels (a : ListAt F n (d+1)) (j : Fin (d+1)) : Subgroup (Single F n) :=
  (signs F n).comap (MulAut.conj (a j.succ)).toMonoidHom

theorem finite_panels (a : ListAt F n (d+1)) (j : Fin (d+1)) :
    Finite (panels a j) :=
  Cofactor.finite_pull (f := (MulAut.conj (a j.succ)).toMonoidHom)
    (MulAut.conj (a j.succ)).injective _

theorem away {i j : Fin (d+2)} {g : Single F n} (h : Carries a b i g) (hj : j ≠ i) :
    ∃ t ∈ signs F n, a j * g = t * b j := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
  exact h k

theorem normalized_move {g v : Single F n} {i : Fin (d+1)}
    (h : Carries a b i.succ g) (h0 : Carries a b 0 v) :
    g * v⁻¹ ∈ Cofactor.moves (panels a) := by
  refine ⟨i,fun j hj => ?_⟩
  obtain ⟨t,ht,et⟩ := away h (Fin.succ_injective d.succ |>.ne hj)
  obtain ⟨w,hw,ew⟩ := away h0 (Fin.succ_ne_zero j)
  change MulAut.conj (a j.succ) (g * v⁻¹) ∈ signs F n
  have he : MulAut.conj (a j.succ) (g * v⁻¹) = t * w⁻¹ := by
    rw [MulAut.conj_apply,← mul_assoc, mul_assoc (a _ * g),← _root_.mul_inv_rev,et,ew]
    group
  rw [he]
  exact (signs F n).mul_mem ht ((signs F n).inv_mem hw)

def normalized (u : Fin (d+2) → Single F n) : Subgroup (Single F n) :=
  Subgroup.closure (Set.range fun i : Fin (d+1) => u i.succ * (u 0)⁻¹)

theorem normalized_faces {u : Fin (d+2) → Single F n} (hu : ∀ i, Carries a b i (u i)) :
    Cofactor.Faces (normalized u) (d+1) := by
  apply Cofactor.faces_closure (panels a) (finite_panels a)
  rintro _ ⟨i,rfl⟩
  exact normalized_move (hu i.succ) (hu 0)

theorem tracks_normalized {u : Fin (d+2) → Single F n} (hu : ∀ i, Carries a b i (u i)) :
    Tracks (normalized u) a b := by
  refine ⟨u 0,fun i => ?_⟩
  cases i using Fin.cases with
  | zero => exact ⟨1,Subgroup.one_mem _,by rw [one_mul]; exact hu 0⟩
  | succ i =>
    exact ⟨_,Subgroup.subset_closure (Set.mem_range_self i),by
      rw [inv_mul_cancel_right]; exact hu i.succ⟩

#print axioms finite_panels
#print axioms away
#print axioms normalized_move
#print axioms normalized_faces
#print axioms tracks_normalized

end WeightProof.Horn

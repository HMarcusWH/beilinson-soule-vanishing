import CofactorBoth

/-!
Using all deletions of a matched pair, including the face chosen for normalization.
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

variable {a b : ListAt F n (d+1)} {u : Fin (d+2) → Single F n}

def atFace (u : Fin (d+2) → Single F n) (i : Fin (d+2)) : normalized u :=
  ⟨u i * (u 0)⁻¹,by
    cases i using Fin.cases with
    | zero => rw [mul_inv_cancel]; exact Subgroup.one_mem _
    | succ i => exact Subgroup.subset_closure (Set.mem_range_self i)⟩

theorem difference {i j l : Fin (d+2)} (h : ∀ i, Carries a b i (u i))
    (hi : j ≠ i) (hl : j ≠ l) :
    MulAut.conj (a j) ((atFace u i * (atFace u l)⁻¹).val) ∈ signs F n := by
  obtain ⟨p,hp,ep⟩ := away (h i) hi
  obtain ⟨q,hq,eq⟩ := away (h l) hl
  have he : MulAut.conj (a j) ((atFace u i * (atFace u l)⁻¹).val) = p*q⁻¹ := by
    change a j * (u i * (u 0)⁻¹ * (u l * (u 0)⁻¹)⁻¹) * (a j)⁻¹ = _
    rw [_root_.mul_inv_rev,inv_inv,← mul_assoc (u i * (u 0)⁻¹),inv_mul_cancel_right,
      ← mul_assoc, mul_assoc (a _ * u i),← _root_.mul_inv_rev,ep,eq]
    group
  rw [he]
  exact (signs F n).mul_mem hp ((signs F n).inv_mem hq)

theorem all_faces (h : ∀ i, Carries a b i (u i)) :
    Cofactor.DoubleFaces (normalized u) (d+2) := by
  let V (j : Fin (d+2)) := (signs F n).comap (MulAut.conj (a j)).toMonoidHom
  let U (j) := (V j).comap (normalized u).subtype
  let p (j : Fin (d+2)) := atFace u (j.succAbove 0)
  have hu (j) : Finite (U j) := by
    let : Finite (V j) := Cofactor.finite_pull
      (f := (MulAut.conj (a j)).toMonoidHom) (MulAut.conj (a j)).injective _
    exact Cofactor.finite_pull (normalized u).subtype_injective (V j)
  have ha (i) : Cofactor.CarriesAllBut U p i (atFace u i) :=
    fun j hj => difference h hj (Fin.succAbove_ne j 0).symm
  have h1 : (1 : normalized u) ∈ Cofactor.arrows U p := by
    have he : atFace u 0 = 1 := Subtype.ext (mul_inv_cancel _)
    rw [← he]
    exact ⟨0,ha 0⟩
  refine ⟨U,p,hu,fun i => ⟨_,ha i⟩,h1,top_unique ?_⟩
  rw [← generation u]
  apply Subgroup.closure_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ,ha i.succ⟩

#print axioms difference
#print axioms all_faces

end WeightProof.Horn

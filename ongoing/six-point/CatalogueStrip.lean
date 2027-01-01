import CatalogueSlice

/-!
Contract an eigenclass in one coordinate and shift the doubling operator on the remaining family.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Catalogue

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}


variable {T : V →ₗ[ℚ] V} {A : Family F T d}

def reduce (T : V →ₗ[ℚ] V) (j : ℕ) := ((2:ℚ)^j)⁻¹ • T

theorem slice_erase (A : Family F T d) (e : p+q=d) (P L : List (Port F H))
    (x : Space F p) (z : Hom H q) (m : ℕ) : slice A e (P ++ ⟨m,1⟩::L) x z = 0 := by
  obtain ⟨n,y,rfl⟩ := full_cover x
  rw [slice_apply,split,List.map_append,List.map_cons]
  let r := MonoidHom.snd (Single F n) H
  exact A.erase (read (MonoidHom.fst _ _) (gate F n) :: P.map (read r))
    (L.map (read r)) m (cross e y z)

theorem slice_pad (A : Family F T d) (e : p+q=d) (P L : List (Port F H))
    (x : Space F p) (z : Hom H q) (a : H →* Single F n) (u : n ≤ m) :
    slice A e (P ++ ⟨m,(SquareGL.pad F u).comp a⟩::L) x z =
    slice A e (P ++ ⟨n,a⟩::L) x z := by
  obtain ⟨k,y,rfl⟩ := full_cover x
  rw [slice_apply,slice_apply,split,split,List.map_append,List.map_append,
    List.map_cons,List.map_cons]
  let r := MonoidHom.snd (Single F k) H
  exact A.pad (read (MonoidHom.fst _ _) (gate F k) :: P.map (read r))
    (L.map (read r)) u (a.comp r) (cross e y z)

def strip (A : Family F T d) (e : p+q=d) (x : Space F p) (j : ℕ)
    (hx : double F p x = (2:ℚ)^j • x) : Family F (reduce T j) q where
  run L := slice A e L x
  change L u y := slice_change A e L u x y
  repeatAll L y := by
    change ((2:ℚ)^j)⁻¹ • T (slice A e L x y) = _
    rw [slice_copy,hx,map_smul,LinearMap.smul_apply,inv_smul_smul₀ (by positivity)]
  erase P L n y := slice_erase A e P L x y n
  pad P L _ _ h a y := slice_pad A e P L x y a h

theorem reduced_band_le (T : V →ₗ[ℚ] V) {k : ℕ} (hj : 0 < j) (hu : j ≤ p) (e : p+q=d) :
    band (reduce T j) k q ≤ band T (k+1) d := by
  refine band_le fun i hi hiq x hx => band_mem (i := j+i) (by omega) (by omega) ?_
  have h0 := congrArg (fun z : V => (2:ℚ)^j • z) hx
  change (2:ℚ)^j • (((2:ℚ)^j)⁻¹ • T x) = (2:ℚ)^j • (2:ℚ)^i • x at h0
  rwa [smul_inv_smul₀ (by positivity),smul_smul,← pow_add] at h0

#print axioms slice_erase
#print axioms slice_pad
#print axioms reduced_band_le

end WeightProof.Catalogue

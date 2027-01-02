import PolarObstruction

/-!
A derivation on the representation ring of any group, evaluated against
any homology class, in weights admitting no positive product.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Polar

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


open Grid

variable {w k : ℕ}

theorem bil_trivial (hd : 0 < d) (x : Hom G d) (f : G →* Single F n) (m : ℕ) :
    bil x f (1 : G →* Single F m) = (m:ℚ) • symbol f x := by
  obtain ⟨E,h⟩ := evaluator hd (fwd d f x)
  have he : (std n).char * (PolyRep.const n m).char = (m:ℚ) • (std n).char := by
    funext a
    rw [char_const,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  have hh := evaluator_mul h (std n) (PolyRep.const n m)
  rw [he,map_smul,h _,gl_std,show (PolyRep.const n m).gl F = 1 from
    MonoidHom.ext fun g => gl_const g,bil,symbol_comp,symbol_comp] at hh
  exact hh.symm

theorem detect_tens (hd : 0 < d) (hs : NoSplit F d w)
    (f : G →* Single F n) (g : G →* Single F m) (x : Hom G d) :
    detect w (tens f g) x = (n:ℚ) • detect w g x + (m:ℚ) • detect w f x := by
  have ht := mixed_span f g hd (LinearMap.ker (detect w (kronGL F n m)))
    (fun p q e hp hq => cross_zero hs e hp hq) x
  rw [LinearMap.mem_ker,map_sub,map_sub,detect_comp,detect_comp,detect_comp] at ht
  change detect w (tens f g) x - pick F d w (bil x f (1 : G →* Single F m)) -
    pick F d w (bil x (1 : G →* Single F n) g) = 0 at ht
  rw [bil_symm x 1,bil_trivial hd,bil_trivial hd,map_smul,map_smul] at ht
  rw [← sub_eq_zero,add_comm,← sub_sub]
  exact ht

theorem detect_leib (hd : 0 < d) (hs : NoSplit F d w) {x : Level F d n}
    {E : Fun n →ₗ[ℚ] K F d} (h : Evaluates x E) (ρ : PolyRep n m) (σ : PolyRep n k) :
    pick F d w (E (ρ.char * σ.char)) =
      (m:ℚ) • pick F d w (E σ.char) + (k:ℚ) • pick F d w (E ρ.char) := by
  rw [evaluator_mul h,h _,h _]
  exact detect_tens hd hs _ _ x

def scale (F : Type) [Field F] (d w : ℕ) : Weight F d w →ₗ[ℚ] Weight F d w :=
  (2:ℚ)^w • LinearMap.id

theorem detect_law (hd : 0 < d) (hs : NoSplit F d w) (f : G →* Single F n)
    (x : Hom G d) : Spectral.Law (scale F d w) n (detect w f x) := by
  obtain ⟨E,h⟩ := evaluator hd (fwd d f x)
  have he : detect w f x = ((pick F d w).comp E) (std n).char := by
    rw [LinearMap.comp_apply,h _,gl_std,symbol_comp,MonoidHom.id_comp,detect_apply]
  rw [he]
  apply Spectral.tangent _ (fun ρ σ => detect_leib hd hs h ρ σ)
  intro k ρ
  rw [LinearMap.comp_apply,LinearMap.comp_apply,evaluator_psi hd h,pick_psi]
  rfl

theorem low_rank (hd : 0 < d) (hs : NoSplit F d w) (h : n < w)
    (f : G →* Single F n) (x : Hom G d) : detect w f x = 0 := by
  suffices hh : detect w f x ∈ (⊥ : Submodule ℚ (Weight F d w)) from hh
  apply (detect_law hd hs f x).mem
  intro i _ hi y he
  change (2:ℚ)^w • y - (2:ℚ)^i • y = 0 at he
  rw [← sub_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (power_ne (by omega))

#print axioms bil_trivial
#print axioms detect_tens
#print axioms detect_leib
#print axioms detect_law
#print axioms low_rank

end WeightProof.Polar

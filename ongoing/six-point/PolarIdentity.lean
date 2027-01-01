import PolarBiadd

/-!
The tensor rule follows by polarization of a one-variable character
identity. No symmetric-square splitting in the coefficient field is used.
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


variable {k : ℕ}

theorem evaluator_mul {x : Level F d n} {E : Fun n →ₗ[ℚ] K F d} (h : Evaluates x E)
    (ρ : PolyRep n m) (σ : PolyRep n k) :
    E (ρ.char * σ.char) = bil x (ρ.gl F) (σ.gl F) := by
  have he : (ρ.prod σ).gl F = tens (ρ.gl F) (σ.gl F) :=
    MonoidHom.ext fun g => gl_prod ρ σ g
  rw [← char_prod,h _,he,bil]

theorem evaluator_sq_mul {x : Level F d n} {E : Fun n →ₗ[ℚ] K F d} (h : Evaluates x E)
    (ρ : PolyRep n m) :
    E (sq n ρ.char * sq n ρ.char) = substBoth x (ρ.gl F) (ρ.gl F) := by
  have ht : ((tensor m).comp ρ).gl F = tens (ρ.gl F) (ρ.gl F) := by
    rw [gl_comp,← tens_id]
    exact MonoidHom.ext fun _ => rfl
  have he : ((wedge m).comp ρ).gl F = exterior (ρ.gl F) := by rw [gl_comp];rfl
  rw [sq_char,mul_sub,mul_smul_comm,sub_mul,sub_mul,smul_mul_assoc,smul_mul_assoc]
  simp only [map_sub,map_smul,evaluator_mul h,ht,he,substBoth,applyLeft]

theorem psi_diagonal (hd : 0 < d) (x : Hom G d) (f : G →* Single F n) :
    Integral.psi F d (bil x f f) = substBoth x f f := by
  obtain ⟨E,h⟩ := evaluator hd (fwd d f x)
  have he : sq n (tensor n).char = sq n (std n).char * sq n (std n).char := by
    rw [tensor,char_prod]
    rfl
  have hh := evaluator_psi hd h (tensor n)
  rw [he,evaluator_sq_mul h,h _,gl_std,← tens_id] at hh
  simp only [substBoth,applyLeft,bil,symbol_comp] at hh
  exact hh.symm

theorem psi_bil (hd : 0 < d) (x : Hom G d) (f : G →* Single F n)
    (g : G →* Single F m) :
    Integral.psi F d (bil x f g) = substBoth x f g := by
  have hh := psi_diagonal hd x (join f g)
  simp only [bil_join hd,bil_join_right hd,substBoth_join hd,substBoth_join_right hd,
    bil_symm x g f,substBoth_symm x g f,map_add,psi_diagonal hd] at hh
  suffices hh' : (2 : ℚ) • (Integral.psi F d (bil x f g) - substBoth x f g) = 0 from
    sub_eq_zero.mp ((smul_eq_zero.mp hh').resolve_left (by norm_num))
  rw [smul_sub,two_smul,two_smul,sub_eq_zero]
  apply add_left_cancel (a := substBoth x f f)
  apply add_right_cancel (b := substBoth x g g)
  simpa only [add_assoc] using hh

#print axioms evaluator_mul
#print axioms evaluator_sq_mul
#print axioms psi_diagonal
#print axioms psi_bil

end WeightProof.Polar

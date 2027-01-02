import PolarCharacter

/-! Adams operations commute with passing to the additive summand. -/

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

def squareSymbols (F : Type) [Field F] {d : ℕ} (hd : 0 < d) :
    Space F d →ₗ[ℚ] K F d := liftFull (psiAt F d) (psiAt_pad hd)

theorem squareSymbols_apply (hd : 0 < d) (x : Level F d n) :
    squareSymbols F hd (put n x) = psiAt F d n x := liftFull_apply _ (psiAt_pad hd) x

theorem squareSymbols_double (hd : 0 < d) (x : Space F d) :
    squareSymbols F hd (double F d x) = (2 : ℚ) • squareSymbols F hd x := by
  obtain ⟨n,x,rfl⟩ := full_cover x
  rw [double_apply,squareSymbols_apply,squareSymbols_apply,psiAt_double hd]

theorem squareSymbols_first (hd : 0 < d) (x : Space F d) :
    squareSymbols F hd (first F d x) = squareSymbols F hd x := by
  let S : K F d →ₗ[ℚ] K F d := (2 : ℚ) • LinearMap.id
  have he (y : Space F d) : S (squareSymbols F hd y) = squareSymbols F hd (double F d y) :=
    (squareSymbols_double hd y).symm
  rw [first,← isolate_map _ he]
  exact isolate_fixed (by rw [pow_one];rfl) _

theorem squareSymbols_prim (hd : 0 < d) (x : K F d) :
    squareSymbols F hd (includePrim F d x) = Integral.psi F d x := by
  obtain ⟨n,_,x,rfl⟩ := Stable.cover 0 x
  rw [prim_apply,squareSymbols_apply,psiAt,LinearMap.sub_apply,LinearMap.smul_apply,
    symbol_primitive hd,symbol_primitive hd,Integral.psi_ι]
  rfl

theorem squareSymbols_project (hd : 0 < d) (x : Space F d) :
    squareSymbols F hd x = Integral.psi F d (project F d x) := by
  rw [← squareSymbols_prim hd,project_spec hd,squareSymbols_first hd]

theorem symbol_psi (hd : 0 < d) (f : G →* Single F n) (x : Hom G d) :
    Integral.psi F d (symbol f x) =
      symbol (tens f f) x - (2 : ℚ) • symbol (exterior f) x := by
  have ht : ((tensor n).gl F).comp f = tens f f := by
    rw [← tens_id]
    exact MonoidHom.ext fun _ => rfl
  rw [symbol_apply,← squareSymbols_project hd,squareSymbols_apply,psiAt,
    LinearMap.sub_apply,LinearMap.smul_apply,symbol_comp,symbol_comp,ht]
  rfl

theorem evaluator_psi (hd : 0 < d) {x : Level F d n} {E : Fun n →ₗ[ℚ] K F d}
    (h : Evaluates x E) (ρ : PolyRep n m) :
    E (sq n ρ.char) = Integral.psi F d (E ρ.char) := by
  rw [psiAt_char h,← squareSymbols_apply hd,squareSymbols_project hd,h ρ,symbol_apply]

theorem symbol_std (x : Level F d n) :
    symbol ((std n).gl F) x = project F d (put n x) := by
  rw [gl_std,symbol_apply,fwd_id]

#print axioms squareSymbols_apply
#print axioms squareSymbols_double
#print axioms squareSymbols_first
#print axioms squareSymbols_prim
#print axioms squareSymbols_project
#print axioms symbol_psi
#print axioms evaluator_psi
#print axioms symbol_std

end WeightProof.Polar

import ConfigPair

/-!
Isomorphism between stable primitives and homology of the simplicial group completion of signed-basis tuples.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.ConfigK

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


def toChain (F : Type) [Field F] (d : ℕ) :
    K F (d+1) →ₗ[ℚ] homology F d :=
  ((realizeSpace F (d+1)).comp (includePrim F (d+1))).codRestrict _ (fun _ => realize_closed _)

theorem toChain_injective (F : Type) [Field F] (d : ℕ) :
    Function.Injective (toChain F d) := by
  intro x y he
  apply by_functionals
  intro l
  obtain ⟨f,ha,hf⟩ := one_realize l
  obtain ⟨w,rfl⟩ := trace_onto f ha
  rw [← hf,← hf,trace_number,trace_number]
  exact congrArg w (congrArg Subtype.val he)

theorem reflect_pairing (l : Residue F (d+1) →ₗ[ℚ] ℚ)
    (h : ∀ x, l (realizeSpace F (d+1) (includePrim F (d+1) x)) = 0)
    (y : homology F d) : l y.val = 0 := by
  obtain ⟨b,hb,ha,he⟩ := one_reflect (trace_add l) (fun x => (trace_number l _).trans (h x))
  have hs : (learn ha).comp (down F d) = l.comp (output F (d+1)).mkQ := by
    apply single_inj
    rw [dual_down,single_learn ha hb,he]
    rfl
  obtain ⟨x,hx⟩ := (output F (d+1)).mkQ_surjective y.val
  have hc : lower F d y.val = 0 := y.property
  rw [← hx] at hc
  change down F d x = 0 at hc
  rw [← hx]
  exact (DFunLike.congr_fun hs x).symm.trans ((congrArg (learn ha) hc).trans (map_zero _))

theorem toChain_surjective (F : Type) [Field F] (d : ℕ) :
    Function.Surjective (toChain F d) := by
  intro y
  let W := LinearMap.range (toChain F d)
  suffices hh : W.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero W).mp hh
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro l
  obtain ⟨r,hr⟩ := (l.comp W.mkQ).exists_extend
  have he (z : homology F d) : r z.val = l (W.mkQ z) := DFunLike.congr_fun hr z
  rw [← he]
  refine reflect_pairing r ?_ y
  intro x
  change r (toChain F d x).val = 0
  have hz : W.mkQ (toChain F d x) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr ⟨x,rfl⟩
  rw [he,hz,map_zero]

def comparison (F : Type) [Field F] (d : ℕ) :
    K F (d+1) ≃ₗ[ℚ] homology F d :=
  LinearEquiv.ofBijective (toChain F d) ⟨toChain_injective _ _,toChain_surjective _ _⟩

theorem comparison_symbol (g : G →* Single F n) (x : Hom G (d+1)) :
    (comparison F d (symbol g x)).val = encodeHom (d+1) ⟨n,g⟩ x := by
  change realizeSpace _ _ (includePrim _ _ (symbol g x)) = _
  rw [symbol_apply,realize_projection (by omega),realize_induced]

#print axioms toChain_injective
#print axioms reflect_pairing
#print axioms toChain_surjective
#print axioms comparison_symbol

end WeightProof.ConfigK

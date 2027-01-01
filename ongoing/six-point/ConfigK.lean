import ConfigHomology
import PoleEdge

/-!
Equivariant comparison in every positive degree and the signed-basis formulation of vanishing.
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


theorem symbol_surjective (x : K F (d+1)) :
    ∃ (n : ℕ) (u : Hom (Single F n) (d+1)), symbol (MonoidHom.id _) u = x := by
  obtain ⟨n,u,he⟩ := full_cover (includePrim F (d+1) x)
  exact ⟨n,u,by rw [symbol_apply,fwd_id,he,project_primitive (by omega)]⟩

theorem comparison_adams (x : K F (d+1)) :
    comparison F d (Integral.psi F (d+1) x) = onHomology F d (comparison F d x) := by
  obtain ⟨n,u,rfl⟩ := symbol_surjective x
  apply Subtype.ext
  rw [symbol_psi (by omega),map_sub,map_smul,onHomology_val,comparison_symbol,onResidue_encode]
  change (comparison F d _).val - (2:ℚ) • (comparison F d _).val = _
  rw [comparison_symbol,comparison_symbol]

def Vanishing (F : Type) [Field F] (q d : ℕ) : Prop :=
  ∀ x : homology F d, onHomology F d x = (2:ℚ)^q • x → x = 0

theorem weight_iff : Vanishes F q (d+1) ↔ Vanishing F q d := by
  constructor
  · intro h x he
    obtain ⟨u,rfl⟩ := (comparison F d).surjective x
    rw [← comparison_adams,← map_smul] at he
    rw [vanish_on h ((comparison F d).injective he),map_zero]
  intro h
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  change K F (d+1) at x
  have he : Integral.psi F (d+1) x = (2:ℚ)^q • x := sub_eq_zero.mp hx
  exact (comparison F d).injective ((h _ (by rw [← comparison_adams,he,map_smul])).trans
    (map_zero _).symm)

def All : Prop :=
  ∀ (F : Type) [Field F] (q d : ℕ), 0 < q → 2*q ≤ d+1 → Vanishing F q d

theorem all_iff : BeilinsonSoule ↔ All := by
  constructor
  · intro h F inst q d hq hd
    exact weight_iff.mp (h F q _ hq hd)
  intro h F inst q d hq hd
  cases d with
  | zero => omega
  | succ d => exact weight_iff.mpr (h F q d hq hd)

def Edge : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k → ∀ q, 2 ≤ q →
    Vanishing (AlgebraicClosure k) q (2*q-1)

theorem edge_iff : BeilinsonSoule ↔ Edge := by
  rw [Pole.edge_iff]
  constructor
  · intro h k inst hk q hq
    apply weight_iff.mp
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*q)]
    exact h _ _ hq
  intro h F inst q hq
  refine (Specialization.closure_iff _ _).mpr ?_ F
  intro k i hk
  have he := weight_iff.mpr (h k hk q hq)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2*q)] at he

#print axioms symbol_surjective
#print axioms comparison_adams
#print axioms weight_iff
#print axioms all_iff
#print axioms edge_iff

end WeightProof.ConfigK

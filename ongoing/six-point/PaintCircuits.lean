import PaintRelation
import RankCircuit

/-!
At the first rank a survivor must admit a normalized configuration cocycle on all simultaneous tests, subject to all the representation identities.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.PaintCircuits

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}


open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

open WeightProof.Newton

def Present (w : ℕ) (x : Cycle (SGroup F n) d) : Prop :=
  ∃ t, Config (arbitraryRows F n) d t ∧ Compatible F n d w t ∧
    Predicts (arbitraryRows F n) x (SGroup F n).subtype t 1

theorem normalized {U : Type} [AddCommGroup U] [Module ℚ U] {y : U} (hy : y ≠ 0) :
    ∃ ℓ : U →ₗ[ℚ] ℚ, ℓ y = 1 := by
  have hh : y ∉ (⊥ : Submodule ℚ U) := hy
  obtain ⟨ℓ,_,he⟩ := LinearMap.exists_extend_of_notMem (K := ℚ) 0 hh (1:ℚ)
  exact ⟨ℓ,he⟩

theorem present (hw : 2 ≤ w) (hd : 2*w ≤ d) {x : Cycle (SGroup F n) d}
    (hx : SingleCircuits.Residual w m x)
    (hy : detect w (SGroup F n).subtype (cl d x) ≠ 0) : Present w x := by
  have hn := hx.rank
  obtain ⟨ℓ,hℓ⟩ := normalized hy
  obtain ⟨t,ht,he⟩ := detects_config (by omega) (by omega) hx.first ℓ
  exact ⟨t,ht,compatible_detect (by omega) hw (noSplit hx.lower hd) hx.first he,
    by rw [← hℓ]; exact predicts_detect he _ _⟩

def Remaining : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k →
    ∀ w d n m, 2 ≤ w → 2*w ≤ d → n < d →
      ∀ x : Cycle (SGroup (AlgebraicClosure k) n) d, SingleCircuits.Residual w m x →
        Present w x → (result w x).val ∈ Boundary _ d

theorem all_iff : BeilinsonSoule ↔ Remaining := by
  rw [LowerRanks.all_iff]
  refine ⟨fun h k _ hk w d n m hw hd hn x hx _ => h k hk w d n m hw hd hn x hx,?_⟩
  intro h k inst hk w d n m hw hd hn x hx
  by_contra ht
  have hr := hx.rank
  rw [result_iff (by omega) (by omega)] at ht
  exact ht ((result_iff (by omega) (by omega) w x).mp
    (h k hk w d n m hw hd hn x hx (present hw hd hx ht)))

#print axioms normalized
#print axioms present
#print axioms all_iff

end WeightProof.PaintCircuits

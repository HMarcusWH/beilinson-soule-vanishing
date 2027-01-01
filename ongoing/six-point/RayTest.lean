import RayTriple
import PaintCircuits

/-!
The ordered projective test is exact modulo the upper triangular subgroup in every positive degree above one. Every weight-two detector in degree at least four factors through it.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Rays

open WeightProof.Frame WeightProof.OneCycle WeightProof.Polar WeightProof.Integral Matrix

variable {F : Type} [Field F] {v w : Vec F 2} {k d : ℕ}

open WeightProof.Newton

theorem plane_data (F : Type) [Field F] : PairData (plane F) (pole F 1) (pole F 0) :=
  ⟨plane_ordered _,pole_first _,pole_pair _,tor_retract _,plane_short _⟩

theorem plane_exact [Infinite F] (hd : 2 ≤ d) {x : Cycle (SGroup F 2) d}
    {S : Finset (SGroup F 2)} {A : List (Label F)} {v : Label F}
    (hw : Within S x.val) (hp : A.length = d) (ha : Ready (plane F) S (A ++ [v])) :
    ClearAt (plane F) d v A x.val ↔
      cl d x ∈ LinearMap.range (fwd d (upper F).subtype) :=
  pair_exact hd (plane_room F _) (plane_data F) hw hp ha

theorem upper_zero (hd : 4 ≤ d) (x : Hom (upper F) d) :
    detect 2 (SGroup F 2).subtype (fwd d (upper F).subtype x) = 0 := by
  have hp : 0 < d := by omega
  have hs := noSplit (earlier_two F) hd
  rw [detect_comp,detect_blocks hp _ (upper_preserves F),low_rank hp hs (by decide : 1 < 2),
    low_rank hp hs (by decide : 1 < 2),zero_add]

theorem plane_accounts (hd : 4 ≤ d) (ℓ : Weight F d 2 →ₗ[ℚ] ℚ) :
    ∃ t, Config (plane F) d t ∧ Accounts (plane F) d t (ℓ.comp (detect 2 (SGroup F 2).subtype)) :=
  pair_functional (by omega) (plane_data F) _ fun y =>
    (congrArg ℓ (upper_zero hd y)).trans (map_zero _)

theorem plane_fills [Infinite F] (hd : 4 ≤ d) {x : Cycle (SGroup F 2) d}
    {S : Finset (SGroup F 2)} {A : List (Label F)} {v : Label F}
    (hw : Within S x.val) (hp : A.length = d) (ha : Ready (plane F) S (A ++ [v]))
    (hc : ClearAt (plane F) d v A x.val) :
    (result 2 x).val ∈ Boundary _ d := by
  rw [result_iff (by omega) (by decide)]
  obtain ⟨y,hy⟩ := (plane_exact (x := x) (by omega) hw hp ha).mp hc
  rw [← hy,upper_zero hd]

def Survives (x : Cycle (SGroup F 2) d) : Prop :=
  ∃ t, Config (plane F) d t ∧ ∀ S, Within S x.val →
    ∀ (A : List (Label F)) (v : Label F), A.length = d →
      Ready (plane F) S (A ++ [v]) → evaluate (plane F) v A t x.val = 1

theorem survive (hd : 4 ≤ d) {x : Cycle (SGroup F 2) d}
    (hx : detect 2 (SGroup F 2).subtype (cl d x) ≠ 0) : Survives x := by
  obtain ⟨ℓ,hℓ⟩ := PaintCircuits.normalized hx
  obtain ⟨t,ht,he⟩ := plane_accounts hd ℓ
  exact ⟨t,ht,fun S hw A v hp ha => (he x S hw A v hp ha).trans hℓ⟩

#print axioms plane_data
#print axioms plane_exact
#print axioms upper_zero
#print axioms plane_accounts
#print axioms plane_fills
#print axioms survive

end WeightProof.Rays

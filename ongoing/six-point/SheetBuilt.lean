import SheetLeibniz

/-!
Eliminate arbitrary rank constructions from representations of rank below the degree, on primitive sources.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Copies

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases




open WeightProof.ConfigK

open WeightProof.Horn
variable {S : Type} [Group S] [Fintype S]


theorem span_small {T : Submodule ℚ (Weight F d q)}
    (hd : 0 < d) (x : Prim G d)
    (h : ∀ k, k < r → ∀ g : G →* Single F k, detect q g x.val ∈ T)
    {f : G →* Single F n} (hf : Built G F r f) : detect q f x.val ∈ T := by
  induction hf with
  | lower g ha => exact h _ ha g
  | constant k => rw [detect_one hd]; exact T.zero_mem
  | equivalent b he _ ih => rwa [detect_conj b he]
  | extension he _ _ il ir => rw [detect_blocks hd _ he]; exact T.add_mem il ir
  | add _ _ il ir => rw [detect_join hd]; exact T.add_mem il ir
  | cancel _ _ il ir => rw [detect_join hd] at il; exact (T.add_mem_iff_left ir).mp il
  | tensor _ _ il ir =>
    rw [primitive_detect hd x]
    exact T.add_mem (T.smul_mem _ ir) (T.smul_mem _ il)
  | wedge _ ih => rw [primitive_wedge hd x]; exact T.smul_mem _ ih

variable [IsAlgClosed F] {U : Subgroup (Single F n)} {a b : ListAt F n (d+1)}

theorem small_built_zero (ha : Vanishes Twin.Qbar q (d+1))
    (h : Cofactor.Faces G (d+1)) (x : Prim G (d+1))
    {f : G →* Single F n} (hb : Built G F (d+1) f) :
    detect q f x.val = 0 :=
  span_small (T := ⊥) (by omega) x (fun _ hm g => small_detect_zero h ha g hm _) hb

theorem cannot_build (ha : Vanishes Twin.Qbar q (d+1))
    (h : Tracks U a b) (hu : Cofactor.Faces U (d+1))
    (hf : Fails q ⟨n,a,b⟩) :
    ¬ Built U F (d+1) U.subtype := by
  obtain ⟨x,hx⟩ := primitive_survivor h hf
  exact fun hb => hx (small_built_zero ha hu x hb)

theorem normalized_obstruction (ha : Vanishes Twin.Qbar q (d+1))
    {u : Fin (d+2) → Single F n} (hu : ∀ i, Horn.Carries a b i (u i))
    (hf : Fails q ⟨n,a,b⟩) :
    ¬ Built (Horn.normalized u) F (d+1) (Horn.normalized u).subtype :=
  cannot_build ha (tracks_normalized hu) (normalized_faces hu) hf

#print axioms span_small
#print axioms small_built_zero
#print axioms cannot_build
#print axioms normalized_obstruction

end WeightProof.Copies

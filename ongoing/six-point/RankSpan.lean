import RankTorus
import FrameStability

/-!
Top-rank generation by the point stabilizer and diagonal torus. This uses rational coefficients throughout.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open Matrix Module WeightProof.Polar

variable {F : Type} [Field F] {m : ℕ}


open Grid WeightProof.Integral

theorem last_and_axis [Infinite F] {W : Submodule ℚ (Chain (Single F (n+1)))}
    (hw : Boundary _ (n+1) ≤ W)
    (hi : ∀ z ∈ Cycle (Last F n) (n+1), push (Last F n).subtype z ∈ W)
    (ht : ∀ z ∈ Cycle (Torus.axis F (n+1)) (n+1), push (Torus.axis F (n+1)).subtype z ∈ W) :
    Cycle _ (n+1) ≤ W := by
  intro x hx
  rw [← Submodule.Quotient.mk_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro ℓ
  let f : Form (Single F (n+1)) := ℓ.comp (W.mkQ.comp N)
  have hf : Global f := by
    intro a y
    simp only [f,shift,LinearMap.comp_apply,N_send]
  have hk (K : Subgroup (Single F (n+1)))
      (hi : ∀ z ∈ Cycle K (n+1), push K.subtype z ∈ W) : Kills K (n+1) f := by
    intro y hy he
    obtain ⟨z,hz,hz',_⟩ := from_subgroup hy he
    have hh := W.add_mem (hw hz') (hi z hz)
    rw [sub_add_cancel] at hh
    change ℓ (W.mkQ (N y)) = 0
    rw [show W.mkQ (N y) = 0 from (Submodule.Quotient.mk_eq_zero W).mpr hh,map_zero]
  have hn := Nat.succ_pos n
  obtain ⟨b,hb',he⟩ := global_partial hn (general_room F hn) (general_swaps F _)
    (general_ordered F _) (general_base hn (last_base F n)) hf (hk _ hi)
    (no_top hn (hk _ ht))
  have hb0 : N (raw x) = 0 := by rw [← bd_eq];exact hx.2
  have hh := he x (graded_le hx.1)
  rw [← global_N hb',hb0,map_zero] at hh
  change ℓ (W.mkQ x) = 0
  change 0 = ℓ (W.mkQ (N x)) at hh
  rwa [N_eq hx.1,eq_comm] at hh

theorem diagonal_preserves (F : Type) [Field F] (n : ℕ) :
    Preserves (n := n) (m := 1) (Torus.axis F (n+1)).subtype := by
  intro a i j
  exact (show Torus.OnAxis a.val from a.property) _ _ (fun h => by
    have := congrArg Fin.val h; simp at this;omega)

theorem top_span [Infinite F] {W : Submodule ℚ (Level F (n+1) (n+1))}
    (hi : LinearMap.range (fwd (n+1) (SquareGL.pad F (Nat.le_succ n))) ≤ W)
    (ht : LinearMap.range (fwd (n+1) (Torus.axis F (n+1)).subtype) ≤ W) :
    ∀ x, x ∈ W := by
  have hc : Cycle _ (n+1) ≤ chainSpace W := by
    refine last_and_axis (chain_boundary W) ?_ ?_
    · intro z hz
      rw [chain_iff (push_cycle _ hz)]
      let y : Cycle (Last F n) (n+1) := ⟨z,hz⟩
      change fwd (n+1) (Last F n).subtype (cl _ y) ∈ W
      rw [last_fwd,← fwd_fwd]
      exact hi ⟨_,rfl⟩
    · intro z hz
      rw [chain_iff (push_cycle _ hz)]
      exact ht ⟨cl _ ⟨z,hz⟩,rfl⟩
  intro x
  obtain ⟨z,rfl⟩ := cl_surj _ x
  exact (chain_iff z.property).mp (hc z.property)

#print axioms last_and_axis
#print axioms diagonal_preserves
#print axioms top_span

end WeightProof.Frame

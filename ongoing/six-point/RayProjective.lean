import RayEvaluation

/-!
Over an algebraically closed field the point test uses full projective coinvariants. A direct projected bar cycle is closed against all alternating invariant cochains one degree lower.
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

variable {A : Label F} {L : List (Label F)} {S : Finset (SGroup F 2)} {t : List (Label F) → ℚ}

variable {x : Cycle (SGroup F 2) d}

theorem scalar_turn (c : Fˣ) (v : Vec F 2) :
    rowAct (GeneralLinearGroup.scalar (Fin 2) c) v = c.val • v := by
  change v ᵥ* Matrix.scalar (Fin 2) c.val = _
  funext i
  rw [scalar_apply,vecMul_diagonal,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem sl_again [IsAlgClosed F] (g : Single F 2) :
    ∃ h : SGroup F 2, ∀ A, Point A → turn h.val A = turn g A := by
  obtain ⟨c,hc⟩ := root_unit (GeneralLinearGroup.det g)⁻¹ (show 0 < 2 by decide)
  let u := GeneralLinearGroup.scalar (Fin 2) c
  have hh : u*g ∈ SGroup F 2 := by
    change GeneralLinearGroup.det (u*g) = 1
    rw [map_mul,GeneralLinearGroup.det_scalar,Fintype.card_fin,hc,inv_mul_cancel]
  refine ⟨⟨u*g,hh⟩,?_⟩
  rintro _ ⟨v,_,rfl⟩
  change turn (u*g) (lineOf v) = _
  rw [turn_mul,turn_line u,scalar_turn,line_smul c.ne_zero]

def Invariant (F : Type) [Field F] (p : ℕ) (t : List (Label F) → ℚ) : Prop :=
  ∀ L, Full (plane F) p L → ∀ g : Single F 2, t (L.map (turn g)) = t L

theorem projective_inv [IsAlgClosed F] (ht : Config (plane F) d t) :
    Invariant F (d+1) t := by
  intro L hL g
  obtain ⟨u,hu⟩ := sl_again g
  have he : L.map (turn g) = move (plane F) u L := by
    apply List.map_congr_left
    exact fun A ha => (hu A ((show Admissible L from hL.1).2 A ha)).symm
  rw [he,ht.inv L hL]

theorem repeat_inv (ht : Signed t) (hi : Invariant F k t) (L : List (Label F))
    (hl : Full (repeated F) k L) (u : SGroup F 2) :
    t (move (repeated F) u L) = t L := by
  by_cases hn : L.Nodup
  · exact hi L ⟨⟨hn,hl.1⟩,hl.2⟩ u.val
  rw [signed_nodup ht L hn,move,signed_nodup ht _ (fun h => hn h.of_map)]

open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate in
theorem point_closed (hd : 0 < d) (x : Cycle (SGroup F 2) d) (ha : Point A)
    (ht : Signed t) (hi : Invariant F d t) : pairAtPoint A (faces t) x.val = 0 := by
  let S := x.val.support.biUnion entries
  have hw : Within S x.val := fun s hs _ h => Finset.mem_biUnion.mpr ⟨s,hs,h⟩
  have hh : evaluate (repeated F) A (List.replicate d A) (faces t) x.val = 0 :=
    read_coboundary x.property hd hw List.length_replicate (constant_ready ha S d)
      (repeat_inv ht hi)
  rwa [same_evaluation,evaluate_single (signed_faces ht) _ _ (graded_le x.property.1)] at hh

#print axioms scalar_turn
#print axioms sl_again
#print axioms projective_inv
#print axioms repeat_inv
#print axioms point_closed

end WeightProof.Rays

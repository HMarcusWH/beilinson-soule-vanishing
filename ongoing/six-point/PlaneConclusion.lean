import PlaneFive
import PlaneLadder
import PlanePalette

/-!
Duality-fixed rational cohomology in degree four is detected at the point stabilizer. Generic choices suffice to test every bar cycle.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Plane

open WeightProof.Frame WeightProof.Rays WeightProof.Polar WeightProof.Integral Matrix

variable {F : Type} [Field F] {v w : Vec F 3} {d q : ℕ}

variable {A C X Y Z : Mark F} {L J : List (Mark F)} {g t : Single F 3}

variable {i j : Fin 3} {h : Row (Single F 3) (Mark F)} {f : Form (Single F 3)}

variable {K : List (Vec F 3)} {s : List (Mark F) → ℚ}

theorem generic_five (hs : Config (space F) 4 s) (ht : ∀ L, faces s L = 0)
    (hk : General K) (hp : K.length = 5) : s (K.map lineOf) = 0 := by
  match K with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at hp
  | [a,b,c,d,e] =>
    refine five_zero (A := lineOf a) (B := lineOf b) (C := lineOf c)
      (X := lineOf d) (Y := lineOf e) hs ht (projected_good hk) ?_ ?_ ?_ ?_ ?_ ?_
    · exact tri_rows (hk [a,b,c] (List.Sublist.cons_cons a (List.Sublist.cons_cons b (List.Sublist.cons_cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.refl [])))))) (by simp)) rfl
    · exact tri_rows (hk [a,b,d] (List.Sublist.cons_cons a (List.Sublist.cons_cons b (List.Sublist.cons c (List.Sublist.cons_cons d (List.Sublist.cons e (List.Sublist.refl [])))))) (by simp)) rfl
    · exact tri_rows (hk [a,b,e] (List.Sublist.cons_cons a (List.Sublist.cons_cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons_cons e (List.Sublist.refl [])))))) (by simp)) rfl
    · exact tri_rows (hk [a,c,d] (List.Sublist.cons_cons a (List.Sublist.cons b (List.Sublist.cons_cons c (List.Sublist.cons_cons d (List.Sublist.cons e (List.Sublist.refl [])))))) (by simp)) rfl
    · exact tri_rows (hk [b,c,d] (List.Sublist.cons a (List.Sublist.cons_cons b (List.Sublist.cons_cons c (List.Sublist.cons_cons d (List.Sublist.cons e (List.Sublist.refl [])))))) (by simp)) rfl
    · exact tri_rows (hk [c,d,e] (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons_cons c (List.Sublist.cons_cons d (List.Sublist.cons_cons e (List.Sublist.refl [])))))) (by simp)) rfl

theorem plane_zero [Infinite F] (ht : Ladder (space F) f 4 0 h)
    {z : Chain (Single F 3)} (hz : z ∈ Cycle (Single F 3) 4) : f z = 0 := by
  obtain ⟨S,A,b,hw,hp,ha⟩ := choices (room_all F (by decide : 0 < 3) 4) z
  have he : Ready (space F) S (A.map lineOf ++ [lineOf b]) := by
    simpa only [List.map_append,List.map_singleton] using projected_ready ha
  have hp' : (A.map lineOf).length = 4 := (List.length_map _).trans hp
  rw [← read_top (by decide) ht hz hw hp' he,evaluate,← read_zero (space F) (lineOf b)
    (A.map lineOf) z]
  refine read_congr (q := 0) (by rw [hp',zero_add]; exact graded_le hz.1) hw ?_
  intro I hi x _ _
  rw [← List.map_singleton,← List.map_append] at hi
  obtain ⟨J,hJ,rfl⟩ := projected_pool hi
  have h0 := generic_five (sample_config (by decide) ht)
    (fun L => by unfold sample;rw [← faces_at,faces_sq,LinearMap.zero_apply])
    (ready_good ha hJ) (by rw [pool_length hJ,List.length_append,hp];rfl)
  rw [scalarRow,h0,zero_smul]
  rfl

theorem duality_detection [Infinite F] (hg : Global f) (hf : ∀ x, f (push (dual F) x) = f x)
    (hk : Kills (pointGroup F) 4 f) (z : Cycle (Single F 3) 4) : f z.val = 0 := by
  obtain ⟨h,hh⟩ := through_four hg hf hk
  exact plane_zero hh z.property

#print axioms generic_five
#print axioms plane_zero
#print axioms duality_detection

end WeightProof.Plane

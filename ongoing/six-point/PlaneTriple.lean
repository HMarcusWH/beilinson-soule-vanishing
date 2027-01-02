import PlaneCollinear

/-!
In the projective plane the alternating two-mark primitive can be made exact on all triples, including the collinear orbit.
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

def chart (L : List (Mark F)) := pole F 2 :: pole F 1 :: L

theorem chart_move (hl : Admissible (A::C::L)) :
    ∃ (u : Single F 3) (J : List (Mark F)), move (space F) u (chart J) = A::C::L ∧
      J.length = L.length ∧ Admissible (chart J) := by
  have he := (List.nodup_cons.mp hl.1).1
  obtain ⟨u,ha,hc⟩ := transitive_pair (hl.2 A (by simp)) (hl.2 C (by simp))
    (fun h => he (by simp [h]))
  let J := move (space F) u⁻¹ L
  have hh : move (space F) u (chart J) = A::C::L := by
    change turn u (pole F 2) :: turn u (pole F 1) :: move (space F) u (move (space F) u⁻¹ L) = _
    rw [ha,hc,← move_mul,inv_mul_cancel,move_one]
  refine ⟨u,J,hh,move_length _ _ _,?_⟩
  have hx : (space F).good (move (space F) u⁻¹ (A::C::L)) :=
    (space F).transport _ hl u⁻¹
  rw [← hh,← move_mul,mul_inv_cancel,move_one] at hx
  exact hx

theorem passes_chart (hn : Natural (space F) h)
    (ht : ∀ J : List (Mark F), J.length = q → Admissible (chart J) →
      Passes (space F) d h (chart J))
    (hl : Full (space F) (q+2) L) : Passes (space F) d h L := by
  have hh := hl.2
  match L with
  | [] | [_] => simp at hh
  | A::C::L =>
    obtain ⟨u,J,hj,hJ,ha⟩ := chart_move hl.1
    exact passes_move hn hj (ht _ (by simp only [List.length_cons] at hh;omega) ha)

theorem triple_vanish (hn : Natural (space F) h) (hs : Signed h)
    (hc : ∀ L, Full (space F) 3 L → Closed d (h L))
    (ht : Passes (space F) d h (tri F))
    (hl : Full (space F) 3 L) : Passes (space F) d h L := by
  refine passes_chart (q := 1) hn ?_ hl
  intro I hi ha
  match I with
  | [] | _::_::_ => simp at hi
  | [X] =>
    by_cases ho : On X
    · exact line_triple hn hs ha ho (hc _ ⟨ha,rfl⟩)
    obtain ⟨u,hu⟩ := independent_default (ha.2 X (by simp [chart])) ho
    exact passes_move hn hu ht

theorem through_three (hg : Global f) (hf : ∀ x, f (push (dual F) x) = f x)
    (hk : Kills (pointGroup F) 4 f) :
    ∃ h, Ladder (space F) f 3 1 h := by
  obtain ⟨t,ht⟩ := swap_exists F 2 1
  obtain ⟨r,h,hr,hn,hs,he⟩ := start_two (starts ht) hg hf hk
  obtain ⟨v,hv,hv'⟩ := fix_triangle (d := 2) (ordered F) (pole_pair F) (tri_turns F)
    (diag_retract F) (tri_full F) hr hn hs he
  refine ladder_next (ordered F) hv ?_
  exact fun _ hl => triple_vanish (natural_faces (ladder_natural hv))
    (signed_faces (ladder_signed hv)) (fun _ => ladder_closed hv) hv' hl

#print axioms chart_move
#print axioms passes_chart
#print axioms triple_vanish
#print axioms through_three

end WeightProof.Plane

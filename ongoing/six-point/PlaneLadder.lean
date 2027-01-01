import PlaneTriple
import PlaneFour

/-!
Close the four-mark stage. Four collinear marks are handled by inserting an exterior mark fixed by the diagonal subgroup.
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

theorem line_cone (hn : Natural (space F) h) (hs : Signed h)
    (hc : ∀ L, Full (space F) 4 L → Closed d (h L))
    (hl : Admissible L) (hp : L.length = 3) (ho : ∀ Z ∈ L, On Z) :
    Passes (space F) d h (pole F 0::L) := by
  have ha : Admissible (pole F 0::L) := by
    refine ⟨List.nodup_cons.mpr ⟨fun h => off_zero F (ho _ h),hl.1⟩,?_⟩
    exact List.forall_mem_cons.mpr ⟨pole_point _ _,hl.2⟩
  match L with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hp
  | [A,B,C] =>
    have hp : [A,B,pole F 0,C].Perm [pole F 0,A,B,C] :=
      List.perm_middle (l₁ := [A,B]) (l₂ := [C])
    have he : A ≠ B := fun h => (List.nodup_cons.mp hl.1).1 (by simp [h])
    have hi := independent_off (hl.2 A (by simp)) (hl.2 B (by simp)) (pole_point F 0)
      he (ho _ (by simp)) (ho _ (by simp)) (off_zero F)
    exact passes_perm hs hp.symm (spanning_vanish hn hs hc (admissible_perm hp ha) hi)

theorem line_quad (hn : Natural (space F) h) (hs : Signed h)
    (hc : ∀ L, Full (space F) 4 L → Closed d (h L)) (ht : ∀ L, faces h L = 0)
    (hl : Admissible (chart [X,Y])) (hx : On X) (hy : On Y) :
    Passes (space F) d h (chart [X,Y]) := by
  have ho : ∀ A ∈ chart [X,Y], On A := by
    intro A ha
    simp [chart] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact on_pole (by decide)
    · exact on_pole (by decide)
    · exact hx
    exact hy
  refine passes_cone (a := pole F 0) hn (hc _ ⟨hl,rfl⟩)
    (line_carries (by simp [chart]) (by simp [chart]) hl ho d) ?_ (ht _) ?_
  · intro z hz
    exact (pole_iff _ _).mpr ((diag_iff _).mp hz.1 _)
  intro I hi he
  refine line_cone hn hs hc ⟨hl.1.sublist hi,fun A ha => hl.2 A (hi.subset ha)⟩
    (Nat.succ.inj he) (fun A ha => ho _ (hi.subset ha))

theorem four_vanish (hn : Natural (space F) h) (hs : Signed h)
    (hc : ∀ L, Full (space F) 4 L → Closed d (h L)) (ht : ∀ L, faces h L = 0)
    (hl : Full (space F) 4 L) : Passes (space F) d h L := by
  refine passes_chart (q := 2) hn ?_ hl
  intro I hi ha
  match I with
  | [] | [_] | _::_::_::_ => simp at hi
  | [X,Y] =>
    by_cases hx : On X
    · by_cases hy : On Y
      · exact line_quad hn hs hc ht ha hx hy
      have hp : (chart [Y,X]).Perm (chart [X,Y]) := ((List.Perm.swap _ _ _).cons _).cons _
      exact passes_perm hs hp.symm (spanning_vanish hn hs hc (admissible_perm hp ha)
        (independent_default (ha.2 _ (by simp [chart])) hy))
    exact spanning_vanish hn hs hc ha (independent_default (ha.2 _ (by simp [chart])) hx)

theorem through_four (hg : Global f) (hf : ∀ x, f (push (dual F) x) = f x)
    (hk : Kills (pointGroup F) 4 f) :
    ∃ h, Ladder (space F) f 4 0 h := by
  obtain ⟨h,hh⟩ := through_three hg hf hk
  apply ladder_next (ordered F) hh
  exact fun _ hl => four_vanish (natural_faces (ladder_natural hh))
    (signed_faces (ladder_signed hh)) (fun _ => ladder_closed hh) (faces_sq h) hl

#print axioms line_cone
#print axioms line_quad
#print axioms four_vanish
#print axioms through_four

end WeightProof.Plane

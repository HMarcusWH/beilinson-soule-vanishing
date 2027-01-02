import PlaneSample

/-!
Intersect the first and second pair-lines of a generic pentad. All five other faces after adjoining that intersection have two exterior points.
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

variable {B : Mark F} {s : List (Mark F) → ℚ}

theorem five_zero (hs : Config (space F) 4 s) (ht : ∀ L, faces s L = 0)
    (hl : Admissible [A,B,C,X,Y]) (h₁ : Independent A B C) (h₂ : Independent A B X)
    (h₃ : Independent A B Y) (h₄ : Independent A C X) (h₅ : Independent B C X)
    (h₆ : Independent C X Y) : s [A,B,C,X,Y] = 0 := by
  have ha := hl.2 A (by simp)
  have hb := hl.2 B (by simp)
  have hc := hl.2 C (by simp)
  have hx := hl.2 X (by simp)
  have hy := hl.2 Y (by simp)
  have hab : A ≠ B := fun h => (List.nodup_cons.mp hl.1).1 (by simp [h])
  have hcx : C ≠ X := fun h =>
    (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hl.1).2).2).1 (by simp [h])
  obtain ⟨g,ga,gb⟩ := through_pair ha hb hab
  obtain ⟨t,tc,tx⟩ := through_pair hc hx hcx
  obtain ⟨Z,hz,gz,tz⟩ := meet_lines g t
  have gc : ¬ On (turn g C) := fun h => no_three h₁ g ⟨ga,gb,h⟩
  have gx : ¬ On (turn g X) := fun h => no_three h₂ g ⟨ga,gb,h⟩
  have gy : ¬ On (turn g Y) := fun h => no_three h₃ g ⟨ga,gb,h⟩
  have ta : ¬ On (turn t A) := fun h => no_three h₄ t ⟨h,tc,tx⟩
  have tb : ¬ On (turn t B) := fun h => no_three h₅ t ⟨h,tc,tx⟩
  have ty : ¬ On (turn t Y) := fun h => no_three h₆ t ⟨tc,tx,h⟩
  have hp (U : Mark F) : [Z,U,C,X,Y].Perm [Z,C,X,U,Y] :=
    (List.perm_middle (a := U) (l₁ := [C,X]) (l₂ := [Y])).symm.cons Z
  have e₁ := sample_perm hs.sign (hp B) (projected_exterior hs hz hc hx hb hy tz tc tx tb ty)
  have e₂ := sample_perm hs.sign (hp A) (projected_exterior hs hz hc hx ha hy tz tc tx ta ty)
  have e₃ := projected_exterior hs hz ha hb hx hy gz ga gb gx gy
  have e₄ := projected_exterior hs hz ha hb hc hy gz ga gb gc gy
  have e₅ := projected_exterior hs hz ha hb hc hx gz ga gb gc gx
  have he := ht [Z,A,B,C,X,Y]
  simpa only [faces,e₁,e₂,e₃,e₄,e₅,sub_zero] using he

#print axioms five_zero

end WeightProof.Plane

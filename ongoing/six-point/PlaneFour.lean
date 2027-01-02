import PlaneCollinear
import RankTop

/-!
A spanning quadruple admits an odd projective symmetry centralizing its pointwise stabilizer.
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

def quad (X : Mark F) := [pole F 2,pole F 1,pole F 0,X]

theorem two_entries (hv : v ≠ 0) (ha : Admissible (quad (lineOf v))) :
    ∃ i j, i ≠ j ∧ v i ≠ 0 ∧ v j ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  by_contra ht
  have he : v = v i • axis F i := by
    funext j
    by_cases h : i = j
    · subst j
      simp [axis_entry]
    have hj : v j = 0 := by_contra fun hn => ht ⟨i,j,h,hi,hn⟩
    simp [hj,axis_entry,h]
  have hx : lineOf v = pole F i := (congrArg lineOf he).trans (line_smul hi _)
  have hh := ha.1
  rw [hx] at hh
  fin_cases i <;> simp [quad] at hh

theorem swap_sign (hs : Signed h) (hne : i ≠ j)
    (hu : ∀ k, turn t (pole F k) = pole F (Equiv.swap i j k)) (ht : turn t X = X) :
    h (move (space F) t (quad X)) = -h (quad X) := by
  change h [turn t (pole F 2),turn t (pole F 1),turn t (pole F 0),turn t X] = _
  rw [hu,hu,hu,ht]
  fin_cases i <;> fin_cases j <;> first
    | contradiction
    | exact hs [] (pole F 2) (pole F 1) [pole F 0,X]
    | exact hs [pole F 2] (pole F 1) (pole F 0) [X]
    | exact signed_jump hs (pole F 0) (pole F 2) [pole F 1] [X]

theorem quad_vanish (hn : Natural (space F) h) (hs : Signed h)
    (ha : Admissible (quad X)) (hc : Closed d (h (quad X))) :
    Passes (space F) d h (quad X) := by
  obtain ⟨v,hv,rfl⟩ := ha.2 X (by simp [quad])
  obtain ⟨i,j,hi,hi',hj'⟩ := two_entries hv ha
  obtain ⟨u,hu,hu',hu''⟩ := swap_scaled hi' hj'
  refine passes_central hn hc (carries_self _ _) (swap_sign hs hi hu hu') ?_
  intro z hz
  have hh := (fixes_all _ _ _).mp hz
  refine hu'' z ((fixes_all _ _ _).mpr ?_) (hh (lineOf v) (by simp [quad]))
  intro Z hZ
  exact hh _ (by simp [tri] at hZ;simp [quad];tauto)

theorem quad_move (hg : move (space F) g (tri F) = [A,C,X]) (Y : Mark F) :
    move (space F) g (quad (turn g⁻¹ Y)) = [A,C,X,Y] := by
  change (tri F ++ [turn g⁻¹ Y]).map (turn g) = _
  change (tri F).map (turn g) = [A,C,X] at hg
  rw [List.map_append,hg,List.map_singleton,← turn_mul,inv_mul_cancel,turn_unit]
  rfl

theorem spanning_vanish (hn : Natural (space F) h) (hs : Signed h)
    (hc : ∀ L, Full (space F) 4 L → Closed d (h L))
    (ha : Admissible [A,C,X,Y]) (hi : Independent A C X) :
    Passes (space F) d h [A,C,X,Y] := by
  obtain ⟨g,hg⟩ := hi
  have hm := quad_move hg Y
  have hh : (space F).good (move (space F) g⁻¹ [A,C,X,Y]) :=
    (space F).transport _ ha g⁻¹
  rw [← hm,← move_mul,mul_inv_cancel,move_one] at hh
  exact passes_move hn hm (quad_vanish hn hs hh (hc _ ⟨hh,rfl⟩))

#print axioms two_entries
#print axioms swap_sign
#print axioms quad_vanish
#print axioms quad_move
#print axioms spanning_vanish

end WeightProof.Plane

import PlaneSwap

/-!
Normalize the two coordinates on which an exchange acts. The rescaled transposition fixes the specified additional projective point.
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

theorem normalize_entries (hi : v i ≠ 0) (hj : v j ≠ 0) :
    ∃ r ∈ diagGroup F, rowAct r v i = rowAct r v j := by
  let s (k : Fin 3) := if v k = 0 then 1 else v k
  have hn (k : Fin 3) : s k ≠ 0 := by
    unfold s
    split
    · exact one_ne_zero
    exact ‹_›
  let a := Matrix.diagonal fun k => (s k)⁻¹
  let b := Matrix.diagonal s
  have hab : a*b = (1 : Mat F 3) := by
    ext k l
    by_cases h : k = l
    · subst k
      simp [a,b,hn]
    simp [a,b,h]
  have hba : b*a = (1 : Mat F 3) := by
    ext k l
    by_cases h : k = l
    · subst k
      simp [a,b,hn]
    simp [a,b,h]
  let r : Single F 3 := ⟨a,b,hab,hba⟩
  have hr : r ∈ diagGroup F := by
    apply (diag_iff r).mpr
    intro k l he
    change a k l = _
    simp [a,he]
  refine ⟨r,hr,?_⟩
  rw [diag_row hr,diag_row hr]
  change v i * a i i = v j * a j j
  simp [a,s,hi,hj]

theorem same_eigen (hi : v i ≠ 0) (hj : v j ≠ 0)
    (hg : g ∈ diagGroup F) (hv : turn g (lineOf v) = lineOf v) :
    g.val i i = g.val j j := by
  rw [turn_line] at hv
  obtain ⟨c,hc⟩ := line_factor hv
  have hh (k : Fin 3) (hk : v k ≠ 0) : g.val k k = c := by
    apply mul_left_cancel₀ hk
    rw [← diag_row hg,← hc,Pi.smul_apply,smul_eq_mul,mul_comm]
  exact (hh i hi).trans (hh j hj).symm

theorem swap_scaled (hi : v i ≠ 0) (hj : v j ≠ 0) :
    ∃ u : Single F 3, (∀ k, turn u (pole F k) = pole F (Equiv.swap i j k)) ∧
      turn u (lineOf v) = lineOf v ∧
      ∀ g ∈ diagGroup F, turn g (lineOf v) = lineOf v → g*u = u*g := by
  obtain ⟨r,hr,he⟩ := normalize_entries hi hj
  obtain ⟨t,ht⟩ := swap_exists F i j
  refine ⟨r*t*r⁻¹,?_,?_,?_⟩
  · intro k
    rw [turn_mul,turn_mul,(pole_iff _ _).mpr ((diag_iff _).mp hr _),swap_pole ht,
      (pole_iff _ _).mpr (Torus.axis_inv ((diag_iff _).mp hr) _)]
  · have hh : rowAct t (rowAct r v) = rowAct r v := by
      funext k
      rw [ht]
      by_cases h : k = i
      · rw [h,Equiv.swap_apply_left,he]
      by_cases h' : k = j
      · rw [h',Equiv.swap_apply_right,he]
      rw [Equiv.swap_apply_of_ne_of_ne h h']
    rw [turn_line,row_mul,row_mul,hh,← row_mul,mul_inv_cancel,row_one]
  intro z hz hv
  have H := Torus.axis_comm ((diag_iff _).mp hz) ((diag_iff _).mp hr)
  have H' := Torus.axis_comm ((diag_iff _).mp hz) (Torus.axis_inv ((diag_iff _).mp hr))
  rw [← mul_assoc,← mul_assoc,H,mul_assoc r z,swap_comm ht hz (same_eigen hi hj hz hv),
    ← mul_assoc,mul_assoc (r*t) z,H',← mul_assoc]

#print axioms normalize_entries
#print axioms same_eigen
#print axioms swap_scaled

end WeightProof.Plane

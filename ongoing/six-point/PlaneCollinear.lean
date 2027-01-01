import PlaneScale
import PlaneLine

/-!
For points on the coordinate line the shear vanishes on the line itself. The diagonal part carries the homology in all degrees.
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

theorem line_values (hg : g ∈ pairGroup F) (hv : v 0 = 0) (k : Fin 3) :
    rowAct g v k = v k * g.val k k := by
  obtain ⟨hl,hr⟩ := (pair_iff _).mp hg
  fin_cases k <;> simp [rowAct,vecMul,dotProduct,Fin.sum_univ_three,hv,
    hl 0 (by decide),hl 1 (by decide),hr 0 (by decide),hr 2 (by decide)]

theorem line_agrees (hg : g ∈ pairGroup F) (ht : t ∈ diagGroup F)
    (h1 : t.val 1 1 = g.val 1 1) (h2 : t.val 2 2 = g.val 2 2)
    (hx : Point X) (ho : On X) : turn t X = turn g X := by
  obtain ⟨v,_,rfl⟩ := hx
  have he := (on_iff v).mp ho
  rw [turn_line,turn_line]
  apply congrArg lineOf
  funext k
  rw [diag_row ht,line_values hg he]
  fin_cases k <;> simp [he,h1,h2]

theorem line_scalar (ht : t ∈ diagGroup F) (he : t.val 1 1 = t.val 2 2)
    (hx : Point X) (ho : On X) : turn t X = X := by
  obtain ⟨v,hv,rfl⟩ := hx
  have hw : rowAct t v = t.val 1 1 • v := by
    funext k
    rw [diag_row ht,Pi.smul_apply,smul_eq_mul,mul_comm]
    fin_cases k <;> simp [(on_iff v).mp ho,he]
  have hn : t.val 1 1 ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hw
    exact hv (row_inj t (hw.trans (map_zero t.val.vecMulLinear).symm))
  rw [turn_line,hw,line_smul hn]

theorem line_carries (h2 : pole F 2 ∈ L) (h1 : pole F 1 ∈ L)
    (hl : Admissible L) (ho : ∀ X ∈ L, On X) (d : ℕ) :
    Carries (fixers (space F) L) (diagGroup F ⊓ fixers (space F) L) d := by
  have hp : fixers (space F) L ≤ pairGroup F := by
    intro z hz
    have hh := (fixes_all _ _ _).mp hz
    change [(space F).act z (pole F 2),(space F).act z (pole F 1)] = _
    rw [hh _ h2,hh _ h1]
  refine inside_carries hp inf_le_right ?_ ?_ d
  · intro a b hb h₁ h₂
    refine ⟨hb,(fixes_all _ _ _).mpr ?_⟩
    intro A ha
    exact (line_agrees (hp a.prop) hb h₁ h₂ (hl.2 _ ha) (ho _ ha)).trans
      ((fixes_all _ _ _).mp a.prop A ha)
  intro b hb he
  exact (fixes_all _ _ _).mpr fun A ha => line_scalar hb he (hl.2 _ ha) (ho _ ha)

theorem line_triple (hn : Natural (space F) h) (hs : Signed h)
    (hl : Admissible [pole F 2,pole F 1,X]) (ho : On X)
    (hc : Closed d (h [pole F 2,pole F 1,X])) :
    Passes (space F) d h [pole F 2,pole F 1,X] := by
  obtain ⟨v,hv,rfl⟩ := hl.2 X (by simp)
  have he : pole F 2 ≠ lineOf v ∧ pole F 1 ≠ lineOf v := by
    have hh := hl.1
    simp at hh
    exact ⟨hh.1.2,hh.2⟩
  obtain ⟨h1,h2⟩ := inside_coordinates hv ((on_iff v).mp ho) (Ne.symm he.1) (Ne.symm he.2)
  obtain ⟨u,hu,hu',hu''⟩ := swap_scaled h2 h1
  have ha : ∀ Y ∈ [pole F 2,pole F 1,lineOf v], On Y := by
    intro Y hy
    simp at hy
    rcases hy with rfl|rfl|rfl
    · exact on_pole (by decide)
    · exact on_pole (by decide)
    exact ho
  refine passes_exchange (u := u) hn hs hc (line_carries (by simp) (by simp) hl ha d) ?_ ?_
  · change [turn u (pole F 2),turn u (pole F 1),turn u (lineOf v)] = _
    rw [hu,hu,hu',Equiv.swap_apply_left,Equiv.swap_apply_right]
  intro z hz
  exact hu'' z hz.1 ((fixes_all _ _ _).mp hz.2 (lineOf v) (by simp))

#print axioms line_values
#print axioms line_agrees
#print axioms line_scalar
#print axioms line_carries
#print axioms line_triple

end WeightProof.Plane

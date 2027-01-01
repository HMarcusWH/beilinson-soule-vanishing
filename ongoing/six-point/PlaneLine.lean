import PlaneBase
import RankReflection

/-!
A coordinate line, its complement, and exchanges of two exterior points by a projectivity fixing the line pointwise.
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

def On (X : Mark F) : Prop := ∀ v ∈ X, v 0 = 0

theorem on_iff (v : Vec F 3) : On (lineOf v) ↔ v 0 = 0 := by
  refine ⟨fun h => h v ⟨1,one_smul _ _⟩,?_⟩
  rintro h _ ⟨c,rfl⟩
  simp [h]

theorem on_pole {i : Fin 3} (hi : i ≠ 0) : On (pole F i) := by
  rw [pole,on_iff]
  simp [axis_entry,hi]

theorem off_zero (F : Type) [Field F] : ¬ On (pole F 0) := by
  rw [pole,on_iff]
  simp [axis_entry]

theorem inside_coordinates (hv : v ≠ 0) (h0 : v 0 = 0)
    (h2 : lineOf v ≠ pole F 2) (h1 : lineOf v ≠ pole F 1) : v 1 ≠ 0 ∧ v 2 ≠ 0 := by
  have h (i : Fin 3) (he : ∀ j, i ≠ j → v j = 0) : lineOf v = pole F i := by
    have hh : v = v i • axis F i := by
      funext j
      by_cases hj : i = j
      · rw [hj];simp [axis_entry]
      simp [axis_entry,hj,he _ hj]
    have hn : v i ≠ 0 := fun hz => hv (by rw [hh,hz,zero_smul])
    exact (congrArg lineOf hh).trans (line_smul hn _)
  constructor
  · intro hz
    refine h2 (h 2 ?_)
    intro j hj
    fin_cases j <;> first | contradiction | exact h0 | exact hz
  intro hz
  refine h1 (h 1 ?_)
  intro j hj
  fin_cases j <;> first | contradiction | exact h0 | exact hz

theorem outside_reflect (hx : Point X) (ho : ¬ On X) :
    ∃ t : Single F 3, turn t X = pole F 0 ∧ turn t (pole F 0) = X ∧
      ∀ A : Mark F, Point A → On A → turn t A = A := by
  obtain ⟨v,_,rfl⟩ := hx
  have h0 := mt (on_iff v).mpr ho
  obtain ⟨t,ht,ht',he⟩ := reflects v 0 h0
  refine ⟨t,?_,?_,?_⟩
  · rw [turn_line,ht,line_smul (neg_ne_zero.mpr h0)]
    rfl
  · rw [pole,← line_smul (neg_ne_zero.mpr h0) (axis F 0),turn_line,ht']
  rintro _ ⟨w,_,rfl⟩ ha
  rw [turn_line,he w ((on_iff w).mp ha)]

theorem outside_swap (hx : Point X) (hy : Point Y) (ho : ¬ On X) (ho' : ¬ On Y) :
    ∃ t : Single F 3, turn t X = Y ∧ turn t Y = X ∧
      ∀ A : Mark F, Point A → On A → turn t A = A := by
  obtain ⟨u,hu,hu',he⟩ := outside_reflect hx ho
  have hY := turn_point u hy
  have h : ¬ On (turn u Y) := by
    intro ht
    have hh := he _ hY ht
    exact ho' ((turn_inj u hh) ▸ ht)
  obtain ⟨t,ht,ht',hf⟩ := outside_reflect hY h
  refine ⟨u*t*u⁻¹,?_,?_,?_⟩
  · rw [turn_mul,turn_mul,hu,ht',← turn_mul,mul_inv_cancel,turn_unit]
  · rw [turn_mul,turn_mul,ht,← hu,← turn_mul,mul_inv_cancel,turn_unit]
  intro A ha hl
  rw [turn_mul,turn_mul,he A ha hl,hf A ha hl]
  exact (turn_inj u) (by rw [← turn_mul,inv_mul_cancel,turn_unit,he A ha hl])

def Independent (A C X : Mark F) :=
  ∃ g : Single F 3, move (space F) g (tri F) = [A,C,X]

theorem independent_off (ha : Point A) (hc : Point C) (hx : Point X) (hne : A ≠ C)
    (ha' : On A) (hc' : On C) (hx' : ¬ On X) : Independent A C X := by
  obtain ⟨v,hv,rfl⟩ := ha
  obtain ⟨w,hw,rfl⟩ := hc
  obtain ⟨u,_,rfl⟩ := hx
  have hi : IndependentRows [v,w] := indep_ofFn (row_pair hv hw hne)
  have he : u ∉ Submodule.span F (points [v,w]) := by
    let T := LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : Fin 3 => F) 0)
    have hT : Submodule.span F (points [v,w]) ≤ T := by
      refine Submodule.span_le.mpr ?_
      intro x hx
      change x 0 = 0
      change x ∈ [v,w] at hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      · exact (on_iff _).mp ha'
      exact (on_iff _).mp hc'
    intro hu
    exact hx' ((on_iff u).mpr (hT hu))
  have hp : [v,w,u].Perm [u,v,w] := List.perm_middle (l₁ := [v,w]) (l₂ := [])
  exact tri_rows (indep_perm hp (rows_extend hi he)) rfl

theorem independent_default (hx : Point X) (ho : ¬ On X) :
    Independent (pole F 2) (pole F 1) X :=
  independent_off (pole_point _ _) (pole_point _ _) hx ((poles F).ne (by decide))
    (on_pole (by decide)) (on_pole (by decide)) ho

#print axioms on_iff
#print axioms on_pole
#print axioms off_zero
#print axioms inside_coordinates
#print axioms outside_reflect
#print axioms outside_swap
#print axioms independent_off
#print axioms independent_default

end WeightProof.Plane

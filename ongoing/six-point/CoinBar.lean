import CoinClimb

/-!
The normalized inhomogeneous bar of a commutative monoid.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.LinearBar

variable {M N G H : Type} [CommMonoid M] [CommMonoid N] [CommGroup G] [CommGroup H]
    {p q d j : ℕ}


variable {f g : List M → ℚ} {K L : List M}

def cob (f : List M → ℚ) : List M → ℚ
  | [] => 0
  | x::L => f L - rest f x L

def initial (G : Type) (f : List M → ℚ) (K : List G) : List M → ℚ :=
  if K = [] then f else 0

omit [CommMonoid M] in
theorem initial_shape (G : Type) (h : Strict f p) : Shape (initial G f) 0 p := by
  constructor
  · intro K hk
    exact ite_eq_right (by rintro rfl; exact hk rfl)
  · intro K L hl
    by_cases hk : K = []
    · rw [initial,ite_eq_left hk,h _ hl]
    · rw [initial,ite_eq_right hk];rfl

theorem initial_normal (G : Type) (h : Clean f) : Normal (initial G f) := by
  intro K L hl
  by_cases hk : K = []
  · rw [initial,ite_eq_left hk,h _ hl]
  · rw [initial,ite_eq_right hk];rfl

theorem step_initial (ι : M →* G) (f : List M → ℚ) :
    step ι (initial G f) = initial G (cob f) := by
  ext K L
  cases K with
  | nil => cases L <;> rfl
  | cons a K =>
    cases L with
    | nil => rfl
    | cons x L => simp [step,initial,turn]; exact rest_null x L

theorem step_empty (ι : M →* G) (b : RowForm G M) : step ι b [] = cob (b []) := by
  ext L
  cases L <;> rfl

theorem cob_cob (f : List M → ℚ) : cob (cob f) = 0 := by
  let ι := unitMap M
  have he := congrFun (step_step ι (initial _ f)) []
  rw [step_empty,step_empty] at he
  exact he

theorem cob_clean (h : Clean f) : Clean (cob f) :=
  step_normal (unitMap M) (initial_normal _ h) []

theorem cob_strict (h : Strict f p) : Strict (cob f) (p+1) :=
  (step_shape (unitMap M) (initial_shape _ h)).2 []

theorem scale_bar (hs : Strict f (p+1)) (hn : Clean f) (hc : cob f = 0) :
    ∃ b : List M → ℚ, Clean b ∧ Strict b p ∧
      ∀ L, cob b L = f (L.map (twice M)) - (2:ℚ)^(p+1) * f L := by
  let G := Completion M
  have hh : step (unitMap M) (faces (initial G f)) = 0 := by
    rw [step_faces,step_initial,hc]
    ext K L
    rw [at_list]
    exact faces_zero fun J _ _ => by simp [initial]
  obtain ⟨c,hnc,hsc,he⟩ := first_mark (fraction_unit M)
    (funext (faces_sq _)) hh (face_shape (initial_shape G hs))
    (face_normal (initial_normal G hn))
  refine ⟨c [],hnc [],hsc.2 [],fun L => ?_⟩
  have h := congrFun (congrFun he [1]) L
  simpa only [flaw,List.map_cons,List.map_nil,faces,sub_zero,initial,ite_true,step_empty] using h

#print axioms initial_shape
#print axioms initial_normal
#print axioms step_initial
#print axioms step_empty
#print axioms cob_cob
#print axioms cob_clean
#print axioms cob_strict
#print axioms scale_bar

end WeightProof.LinearBar

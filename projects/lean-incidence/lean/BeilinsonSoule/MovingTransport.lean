module

public import BeilinsonSoule.MovingChains

/-!
Arbitrary closed packets, with a precise obstruction after identification
of the fixed faces. The input and output are rational finite chains.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Moving

open Finset

variable {X I : Type*}

def tail5 (u : X) : Four X → Five X := fun q => (q,u)
def tail6 (v : X) : Five X → Six X := fun x => (x,v)
def tail4 (u : X) : Three X → Four X := fun t => (t.1,t.2.1,t.2.2,u)

def carry (u v : X) : Free (Four X) →ₗ[ℚ] Free (Six X) :=
  (push (tail6 v)).comp (push (tail5 u))

theorem face_tail (u : X) (c : Free (Four X)) :
    D5 (push (tail5 u) c) = push (tail4 u) (D4 c) + c := by
  have h : D5.comp (push (tail5 u)) = (push (tail4 u)).comp D4 + LinearMap.id := by
    apply checkAtoms
    rintro ⟨a,b,c,d⟩
    simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply,D5,D4,push_atom,
      eval_atom,tail4,tail5,d4,d5,map_sub,map_add]
  exact DFunLike.congr_fun h c

theorem face_tail6 (v : X) (z : Free (Five X)) :
    D6 (push (tail6 v) z) = push (tail5 v) (D5 z) - z := by
  have h : D6.comp (push (tail6 v)) = (push (tail5 v)).comp D5 - LinearMap.id := by
    apply checkAtoms
    rintro ⟨⟨a,b,c,d⟩,e⟩
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply,D5,D6,push_atom,
      eval_atom,tail5,tail6,d5,d6,map_sub,map_add]
  exact DFunLike.congr_fun h z

theorem transport (u v : X) {c : Free (Four X)} (h : D4 c = 0) :
    D6 (carry u v c) = push (tail5 v) c - push (tail5 u) c := by
  simp only [carry,LinearMap.comp_apply,face_tail6,face_tail,h,map_zero,zero_add]

theorem fresh (u v w : X) {c : Free (Four X)} (h : D4 c = 0) :
    D6 (carry u w c - carry v w c) = push (tail5 v) c - push (tail5 u) c := by
  rw [map_sub,transport u w h,transport v w h]
  abel

theorem collect (s : Finset I) (u : I → X) (v : X) (c : I → Free (Four X))
    (h : ∀ i ∈ s, D4 (c i) = 0) :
    D6 (-(∑ i ∈ s, carry (u i) v (c i))) =
      (∑ i ∈ s, push (tail5 (u i)) (c i)) - push (tail5 v) (∑ i ∈ s, c i) := by
  rw [map_neg,map_sum,map_sum,← sum_sub_distrib,← sum_neg_distrib]
  exact sum_congr rfl fun i hi => by rw [transport _ _ (h i hi),neg_sub]

theorem residual (s : Finset I) (u : I → X) (v : X) (c : I → Free (Four X))
    (h : ∀ i ∈ s, D4 (c i) = 0) (z : Free (Five X))
    (hz : D5 z = ∑ i ∈ s, c i) :
    D6 (push (tail6 v) z - ∑ i ∈ s, carry (u i) v (c i)) =
      (∑ i ∈ s, push (tail5 (u i)) (c i)) - z := by
  rw [sub_eq_add_neg,map_add,collect s u v c h,face_tail6,hz]
  abel

/-- The submodule R contains the allowed identifications on fixed
five-lists. In the corresponding quotient an arbitrary change of
primitive is detected by the image of R on closed four-lists. -/
theorem obstruction (p : X) (R : Submodule ℚ (Free (Five X))) (z : Free (Five X)) :
    D5 z ∈ R.map D5 ↔ ∃ r ∈ R, ∃ y, r + D6 y = z := by
  constructor
  · rintro ⟨r,hr,e⟩
    obtain ⟨y,hy⟩ := (exact5 p (z-r)).mp (by rw [map_sub,e,sub_self])
    exact ⟨r,hr,y,by rw [hy]; abel⟩
  · rintro ⟨r,hr,y,rfl⟩
    exact ⟨r,hr,by rw [map_add,D5_D6,add_zero]⟩

theorem descent (p : X) (R : Submodule ℚ (Free (Five X)))
    (T : Submodule ℚ (Free (Four X))) :
    (∀ z, D5 z ∈ T → ∃ r ∈ R, ∃ y, r + D6 y = z) ↔
      (∀ c ∈ T, D4 c = 0 → c ∈ R.map D5) := by
  constructor
  · intro h c hc eq
    obtain ⟨z,rfl⟩ := (exact4 p c).mp eq
    exact (obstruction p _ _).mpr (h z hc)
  · intro h z hz
    exact (obstruction p _ _).mp (h _ hz (D4_D5 z))

end BeilinsonSoule.Moving

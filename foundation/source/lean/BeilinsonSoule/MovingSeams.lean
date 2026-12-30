module

public import BeilinsonSoule.MovingTerminal

/-!
Localized transport. Each term can be closed at its own fixed point,
leaving an explicit interface. Interfaces preserved by a projectivity
interchanging the two anchors are translation differences of cycles.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Moving

open Finset

variable {X I : Type*}

def join3 (p : X) := push (prepend4 p)

theorem join3_boundary (p : X) (w : Free (Four X)) :
    D4 (join3 p (D4 w)) = D4 w := by
  have m := congrArg D4 (cone4 p w)
  rw [map_add,D4_D5,zero_add] at m
  exact m

theorem join3_natural {Y : Type*} (f : X → Y) (p : X) (w : Free (Three X)) :
    push (map4 f) (join3 p w) = join3 (f p) (push (map3 f) w) := by
  unfold join3
  rw [push_comp,push_comp]
  rfl

variable {G : Type*} [Group G] [MulAction G X]

def jump (g : G) : Free (Four X) →ₗ[ℚ] Free (Four X) :=
  push (map4 (act g)) - LinearMap.id

def defect (g : G) (w : Free (Four X)) := D4 (jump g w)

theorem jump_mem (g : G) {b : Free (Four X)} (h : D4 b = 0) :
    jump g b ∈ closedMoves (act (G:=G)) :=
  Submodule.subset_span ⟨g,b,h,rfl⟩

theorem localized (g : G) (p : X) (hp : g • p = p) (w : Free (Four X)) :
    jump g w - join3 p (defect g w) ∈ closedMoves (act (G:=G)) := by
  have e : jump g (join3 p (D4 w)) = join3 p (defect g w) := by
    simp only [jump,defect,LinearMap.sub_apply,LinearMap.id_apply,map_sub,natural4,
      join3_natural,act,hp]
  rw [← e,← map_sub]
  exact jump_mem g (by rw [map_sub,join3_boundary,sub_self])

theorem many_anchors (s : Finset I) (g : I → G) (p : I → X) (w : I → Free (Four X))
    (h : ∀ i ∈ s, g i • p i = p i) :
    (∑ i ∈ s, jump (g i) (w i)) - (∑ i ∈ s, join3 (p i) (defect (g i) (w i)))
      ∈ closedMoves (act (G:=G)) := by
  rw [← sum_sub_distrib]
  exact Submodule.sum_mem _ (fun i hi => localized _ _ (h i hi) _)

theorem common_anchor (s : Finset I) (g : I → G) (p : X) (w : I → Free (Four X))
    (h : ∀ i ∈ s, g i • p = p) (e : D4 (∑ i ∈ s, jump (g i) (w i)) = 0) :
    packet (1:G) (∑ i ∈ s, jump (g i) (w i)) ∈ twoLetters G X := by
  apply two_suffice
  have m := many_anchors s g (fun _ => p) w h
  simp only [defect,← map_sum,e,map_zero,sub_zero] at m
  exact m

theorem fixed_average (g : G) (s : Finset I) (p : I → X) (a : I → ℚ)
    (w : Free (Four X)) (ha : ∑ i ∈ s, a i = 1)
    (inv : ∀ z : Free (Three X),
      ∑ i ∈ s, a i • join3 (g • p i) z = ∑ i ∈ s, a i • join3 (p i) z) :
    jump g w - (∑ i ∈ s, a i • join3 (p i) (defect g w)) ∈ closedMoves (act (G:=G)) := by
  let b := ∑ i ∈ s, a i • join3 (p i) (D4 w)
  have m : D4 (w-b) = 0 := by
    unfold b
    simp only [map_sub,map_sum,map_smul,join3_boundary,← sum_smul,ha,one_smul,sub_self]
  have e : jump g b = ∑ i ∈ s, a i • join3 (p i) (defect g w) := by
    simp only [b,jump,defect,LinearMap.sub_apply,LinearMap.id_apply,map_sub,natural4,
      map_sum,map_smul,join3_natural,smul_sub,sum_sub_distrib]
    exact congrArg (fun y => y - b) (inv (push (map3 (act g)) (D4 w)))
  rw [← e,← map_sub]
  exact jump_mem g m

theorem interface (p q t : X) (h : G) (hp : h • p = q) (ht : h • t = t)
    {r : Free (Three X)} (hr : push (map3 (act h)) r = r)
    (k : ∃ w, D4 w = r) :
    join3 p r - join3 q r ∈ closedMoves (act (G:=G)) := by
  have m : D4 (join3 t r - join3 p r) = 0 := by
    obtain ⟨w,rfl⟩ := k
    rw [map_sub,join3_boundary,join3_boundary,sub_self]
  have e := jump_mem h m
  simp only [jump,LinearMap.sub_apply,LinearMap.id_apply,map_sub,join3_natural,hr,
    show act h t = t from ht,show act h p = q from hp] at e
  convert e using 1
  abel

theorem flip_interface (p q : X) (h : G) (hp : h • p = q) (hq : h • q = p)
    {r : Free (Three X)} (hr : push (map3 (act h)) r = r)
    (k : ∃ w, D4 w = r) :
    join3 p r - join3 q r ∈ closedMoves (act (G:=G)) := by
  have m : D4 (join3 q r - join3 p r) = 0 := by
    obtain ⟨w,rfl⟩ := k
    rw [map_sub,join3_boundary,join3_boundary,sub_self]
  have e := jump_mem h m
  simp only [jump,LinearMap.sub_apply,LinearMap.id_apply,map_sub,join3_natural,hr,
    show act h p = q from hp,show act h q = p from hq] at e
  have h2 : (2:ℚ) • (join3 p r - join3 q r) ∈ closedMoves (act (G:=G)) := by
    rw [two_smul]
    convert e using 1
    abel
  simpa only [smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℚ) ≠ 0),one_smul]
    using (closedMoves (act (G:=G) (X:=X))).smul_mem (2:ℚ)⁻¹ h2

end BeilinsonSoule.Moving

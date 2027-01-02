import GridCross
import GridReduced

/-! A reduced diagonal is a sum of products in positive bidegrees. -/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

namespace WeightProof.Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H]

variable [Group I]

theorem recover_cross {x : Chain (G × H)} (hx : x ∈ Cycle _ d) :
    x - shuffle d (testBox d x) ∈ Boundary _ d := by
  have hh := back_boundary (test_difference hx)
  rw [map_sub,map_sub,image,LinearMap.comp_apply,back_normalize] at hh
  have h := (Boundary _ _).add_mem (retract_cycle hx) hh
  unfold turn at h
  rw [LinearMap.comp_apply,sub_add_sub_cancel] at h
  exact h

theorem diff_cycle (f : G →* H) {x : Chain G} (hx : x ∈ Cycle G d) :
    diffAct f x ∈ Cycle H d :=
  (Cycle _ d).sub_mem (project_cycle (push_graded f hx.1)) (project_cycle (push_graded _ hx.1))

def chainSpace (W : Submodule ℚ (Hom G d)) : Submodule ℚ (Chain G) :=
  (W.comap (cl d)).map (Cycle G d).subtype

theorem chain_iff {W : Submodule ℚ (Hom G d)} {x : Chain G} (hx : x ∈ Cycle G d) :
    x ∈ chainSpace W ↔ cl d ⟨x,hx⟩ ∈ W := by
  constructor
  · rintro ⟨y,hy,he⟩
    rw [show (⟨x,hx⟩ : Cycle G d) = y from Subtype.ext he.symm]
    exact hy
  intro hh
  exact ⟨⟨x,hx⟩,hh,rfl⟩

theorem chain_boundary (W : Submodule ℚ (Hom G d)) : Boundary G d ≤ chainSpace W := by
  intro x hx
  have h : x ∈ Cycle _ d := boundary_le hx
  rw [chain_iff h,(cl_zero d ⟨x,h⟩).mpr hx]
  exact W.zero_mem

theorem mixed_span (f : G →* H) (g : G →* I) (hd : 0 < d)
    (W : Submodule ℚ (Hom (H × I) d))
    (h : ∀ p q (e : p+q=d), 0 < p → 0 < q →
      ∀ (u : Hom H p) (v : Hom I q), cross e u v ∈ W)
    (x : Hom G d) :
    fwd d (f.prod g) x - fwd d (f.prod 1) x - fwd d ((1 : G →* H).prod g) x ∈ W := by
  obtain ⟨z,rfl⟩ := cl_surj d x
  rw [fwd_cl,fwd_cl,fwd_cl,← map_sub,← map_sub]
  have hx := mixed_cycle f g z.property
  suffices hh : mixed f g z.val ∈ chainSpace W from (chain_iff hx).mp hh
  have h1 := chain_boundary W (recover_cross hx)
  refine ((chainSpace W).sub_mem_iff_left ?_).mp h1
  rw [test_mixed f g hd z.property,testBox,image,LinearMap.comp_apply,LinearMap.comp_apply]
  have he := front_total (graded_le (push_cycle (diag G) z.property).1)
  apply by_total ((shuffle d).comp ((boxMap (diffAct f) (diffAct g)).comp
    (splitMap.comp normalize))) he
  intro s t e
  simp only [LinearMap.comp_apply,← rect_one,normalize_rect,splitMap,box_rect]
  have hs := project_cycle (N_graded (one_mem s))
  have ht := project_cycle (N_graded (one_mem t))
  by_cases hp : s.len = 0
  · rw [diff_zero f (hp ▸ hs),map_zero,LinearMap.zero_apply,map_zero]
    exact (chainSpace W).zero_mem
  by_cases hq : t.len = 0
  · rw [diff_zero g (hq ▸ ht),map_zero,map_zero]
    exact (chainSpace W).zero_mem
  have a := diff_cycle f hs
  have b := diff_cycle g ht
  rw [chain_iff (shuffle_rect e a b)]
  exact h s.len t.len e (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hq)
    (cl _ ⟨_,a⟩) (cl _ ⟨_,b⟩)

#print axioms recover_cross
#print axioms diff_cycle
#print axioms chain_iff
#print axioms chain_boundary
#print axioms mixed_span

end WeightProof.Grid

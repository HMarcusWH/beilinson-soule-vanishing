import FrameDegree
import GridReduced

/-!
A left inverse on positive bidegrees suffices to reflect primitivity.
The boundary groups in degree d need no injectivity assumption.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open Grid

variable {H : Type} [Group H] {f : G →* H}

theorem retract_action (hi : Function.Injective (fwd p f)) :
    ∃ r : Chain H →ₗ[ℚ] Chain G, ∀ x ∈ Cycle G p, r (act f x) = project x := by
  let S : Set (Chain H × Chain G) := {u | ∃ x ∈ Cycle G p, act f x = u.1 ∧ project x = u.2}
  have hz : (0 : Chain H × Chain G) ∈ S :=
    ⟨0,(Cycle _ p).zero_mem,map_zero _,map_zero _⟩
  have ha : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S := by
    rintro u ⟨x,hx,he,hf⟩ v ⟨y,hy,he',hf'⟩
    exact ⟨x+y,(Cycle G p).add_mem hx hy,by rw [map_add,he,he'];rfl,
      by rw [map_add,hf,hf'];rfl⟩
  have hg : ∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u.2 = v.2 := by
    rintro u ⟨x,hx,he,hf⟩ v ⟨y,hy,he',hf'⟩ h
    let z : Cycle G p := ⟨x-y,(Cycle G p).sub_mem hx hy⟩
    have hh : act f z.val = 0 := by
      change act f (x-y) = 0
      rw [map_sub,he,he',h,sub_self]
    have hb : push f z.val ∈ Boundary H p := by
      have hn : bd (push f z.val) = 0 := (push_cycle f z.property).2
      change project (push f z.val) = 0 at hh
      rw [project_eq,hn,map_zero,sub_zero,sub_eq_zero] at hh
      exact ⟨rise (push f z.val),rise_graded (send_degree _ (graded_le z.property.1)),hh.symm⟩
    have hz' : cl p z = 0 := hi (by rw [map_zero,fwd_cl,cl_zero];exact hb)
    rw [← hf,← hf',← sub_eq_zero,← map_sub]
    exact project_boundary ((cl_zero _ _).mp hz')
  obtain ⟨r,hr⟩ := graph_extension S ⟨0,hz⟩ ha hg
  exact ⟨r,fun x hx => hr (_,_) ⟨x,hx,rfl,rfl⟩⟩

omit [Group G] in
theorem portion_else (hp : p ≠ q) {x : Chain G} (hx : x ∈ Degree G q) :
    portion p x = 0 := by
  rw [expand x,map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  have h : s.len = q := (Finsupp.mem_supported _ _).mp hx hs
  rw [map_smul,portion_one,ite_eq_right (show s.len ≠ p by rw [h];exact Ne.symm hp),smul_zero]

def PartialInverse (f : G →* H) (d : ℕ) (r : Chain H →ₗ[ℚ] Chain G) :=
  ∀ p, 0 < p → p < d → ∀ x ∈ Cycle G p, r (act f x) = project x

theorem retract_below (hi : ∀ p, 0 < p → p < d → Function.Injective (fwd p f)) :
    ∃ r, PartialInverse f d r := by
  have he (p : ℕ) : ∃ r : Chain H →ₗ[ℚ] Chain G, 0 < p → p < d →
      ∀ x ∈ Cycle G p, r (act f x) = project x := by
    by_cases h : 0 < p ∧ p < d
    · obtain ⟨r,hr⟩ := retract_action (hi p h.1 h.2)
      exact ⟨r,fun _ _ => hr⟩
    exact ⟨0,fun h1 h2 => False.elim (h ⟨h1,h2⟩)⟩
  choose r hr using he
  refine ⟨∑ p ∈ Finset.range d, (r p).comp (portion p),?_⟩
  intro p hp hpd x hx
  have hm : act f x ∈ Degree H p := project_degree (send_degree _ (graded_le hx.1))
  rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr hpd),
    LinearMap.comp_apply,portion_eq hm,hr p hp hpd x hx]
  intro q _ hq
  rw [LinearMap.comp_apply,portion_else hq hm,map_zero]

#print axioms retract_action
#print axioms portion_else
#print axioms retract_below

end WeightProof.Frame

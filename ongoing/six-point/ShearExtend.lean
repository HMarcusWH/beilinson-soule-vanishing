import AnchorTransport

/-!
Extending a solution on representatives when the input commutes
with translations only modulo relations. This generalizes the
extension step of WeightProof.Modular.finish_degree.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Shear

open WeightProof.Modular WeightProof.Anchor

variable {G H : Type} [Group G] [Group H] {d : ℕ} {K : Subgroup H} {x : Chain H}

variable {f g : G →* H} {e p : Chain G →ₗ[ℚ] Chain H}

def Commutes (f : G →* H) (K : Subgroup H) (e : Chain G →ₗ[ℚ] Chain H) :=
  ∀ a z, e (shift a z) - shift (f a) (e z) ∈ rel (K : Set H)

def Normalizes (f : G →* H) (K : Subgroup H) :=
  ∀ a b, b ∈ K → (f a)⁻¹ * b * f a ∈ K

theorem solve_on_cores (norm : Normalizes f K) (hc : Commutes f K e)
    (solve : ∀ z ∈ Degree G d, ∃ w ∈ Degree H (d+1), e z - raw w ∈ rel (K : Set H)) :
    ∃ q, Equivariant f q ∧ (∀ z ∈ Degree G d, q z ∈ Degree H (d+1)) ∧
      ∀ z ∈ Degree G d, e z - raw (q z) ∈ rel (K : Set H) := by
  have lives (s : Slat G) (hs : s.len = d) : one s ∈ Degree G d :=
    Finsupp.single_mem_supported _ _ hs
  have lift (s : Slat G) : ∃ w, s.len = d →
      w ∈ Degree H (d+1) ∧ e (one s) - raw w ∈ rel (K : Set H) := by
    by_cases h : s.len = d
    · obtain ⟨w,hw,he⟩ := solve _ (lives s h)
      exact ⟨w,fun _ => ⟨hw,he⟩⟩
    · exact ⟨0,fun e => False.elim (h e)⟩
  choose w hw using lift
  refine ⟨extend f w,extend_equivariant _ _,?_,?_⟩
  · intro z hz
    refine by_support _ hz fun s (hs : s.len = d) => ?_
    rw [extend_one]
    exact send_degree _ (hw s.core (s.len_core.trans hs)).1
  · intro z hz
    let r : Chain G →ₗ[ℚ] Chain H := e - raw.comp (extend f w)
    suffices h : r z ∈ rel (K : Set H) by
      simpa only [r,LinearMap.sub_apply,LinearMap.comp_apply] using h
    refine by_support r hz fun s (hs : s.len = d) => ?_
    have h := stable (hw s.core (s.len_core.trans hs)).2 (norm s.head)
    have h1 := hc s.head (one s.core)
    have hm : shift s.head (one s.core) = one s := by
      change send (· * s.head) (one s.core) = one s
      rw [send_one,show Slat.map (· * s.head) s.core = s from tag_core s]
    rw [hm] at h1
    rw [map_sub] at h
    have hh := (rel (K : Set H)).add_mem h1 h
    rw [sub_add_sub_cancel] at hh
    simp only [r,LinearMap.sub_apply,LinearMap.comp_apply]
    rw [extend_one,shift,raw_send]
    exact hh

theorem start_commutes (diff : ∀ a, (f a)⁻¹ * g a ∈ K) :
    Commutes f K (push f - push g) := by
  intro a z
  have hh := error_shift diff (p := 0) (by intro a z;simp) a z
  simpa only [error, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    sub_zero] using hh

theorem commutes_sub (hc : Commutes f K e) (h : Equivariant f p) :
    Commutes f K (e - p.comp raw) := by
  intro a z
  have hr : raw (shift a z) = shift a (raw z) := raw_send _ _
  rw [LinearMap.sub_apply,LinearMap.comp_apply,hr,h a,LinearMap.sub_apply,
    LinearMap.comp_apply,map_sub,sub_sub_sub_cancel_right]
  exact hc a z

theorem start_solution (norm : Normalizes f K) (diff : ∀ a, (f a)⁻¹ * g a ∈ K) :
    ∃ q, Equivariant f q ∧ (∀ z ∈ Degree G 0, q z ∈ Degree H 1) ∧
      ∀ z ∈ Degree G 0, (push f - push g) z - raw (q z) ∈ rel (K : Set H) := by
  apply solve_on_cores norm (start_commutes diff)
  intro z hz
  let v := (push f - push g) z
  have hv : v ∈ Degree H 0 := (Degree ..).sub_mem (send_degree _ hz) (send_degree _ hz)
  have he : ε v = 0 := by rw [show v = push f z - push g z from rfl,map_sub,push_aug,push_aug,sub_self]
  refine ⟨cone 1 v,cone_degree _ hv,?_⟩
  rw [raw_cone,raw_zero hv,map_zero,sub_zero,he,zero_smul,sub_zero,sub_self]
  exact (rel _).zero_mem

#print axioms solve_on_cores
#print axioms start_commutes
#print axioms commutes_sub
#print axioms start_solution

end WeightProof.Shear

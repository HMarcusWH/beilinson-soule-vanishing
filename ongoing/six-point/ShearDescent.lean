import ShearOperator
import ShearExtend

/-!
A translated correction in each positive degree suffices. The resulting
argument uses the actual subgroup relations, without requiring the
subgroup to be locally finite.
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

/-- One degree of descent. The operator can change with the degree. -/
structure Move (f : G →* H) (K : Subgroup H) (d : ℕ)
    (T : Chain H →ₗ[ℚ] Chain H) : Prop where
  degree : ∀ i, ∀ z ∈ Degree H i, T z ∈ Degree H i
  chain : ∀ z, raw (T z) = T (raw z)
  forget : ∀ z, N (T z) = N z
  compatible : ∀ x : Chain G →ₗ[ℚ] Chain H, Commutes f K x → Commutes f K (T.comp x)
  clean : ∀ z ∈ Degree H d, raw z ∈ rel (K : Set H) →
    ∃ w ∈ Degree H (d+1), T z - raw w ∈ rel (K : Set H)

theorem scalar_move {t : H} {σ : K →* K} {c : ℚ} (h : Acts t σ)
    (hc : 1 ≠ c) (hs : ScalarAt σ d c) (ht : ∀ a, f a * t = t * f a) :
    Move f K d (step t c) := by
  refine ⟨fun _ _ hz => step_degree _ _ hz,step_raw _ _,step_N _ hc,?_,fun _ => step_fill h hs⟩
  intro x hx a z
  have he (y : Chain H) : step t c (shift (f a) y) = shift (f a) (step t c y) := by
    rw [step_apply,step_apply,map_smul,map_sub,map_smul,← shift_mul,← shift_mul,ht]
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← he,← map_sub]
  exact step_rel h (hx a z) c

structure Progress (f g : G →* H) (K : Subgroup H) (d : ℕ)
    (e p : Chain G →ₗ[ℚ] Chain H) : Prop where
  degree : ∀ i, ∀ z ∈ Degree G i, e z ∈ Degree H i
  chain : ∀ z, raw (e z) = e (raw z)
  forget : ∀ z, N (e z) = N ((push f - push g) z)
  compatible : Commutes f K e
  equiv : Equivariant f p
  order : ∀ z ∈ Degree G d, p z ∈ Degree H (d+1)
  solved : ∀ z ∈ Degree G d, raw z = 0 → e z - raw (p z) ∈ rel (K : Set H)

theorem start_progress (norm : Normalizes f K) (diff : ∀ a, (f a)⁻¹ * g a ∈ K) :
    ∃ e p, Progress f g K 0 e p := by
  obtain ⟨p,hp,hm,hh⟩ := start_solution norm diff
  refine ⟨push f - push g,p,?_,?_,fun _ => rfl,start_commutes diff,hp,hm,fun z hz _ => hh z hz⟩
  · intro i z hz
    exact (Degree _ _).sub_mem (send_degree _ hz) (send_degree _ hz)
  intro z
  simp only [LinearMap.sub_apply,map_sub,raw_push]

theorem next_progress (norm : Normalizes f K) (hp : Progress f g K d e p)
    {T : Chain H →ₗ[ℚ] Chain H} (h : Move f K (d+1) T) :
    ∃ q, Progress f g K (d+1) (T.comp e) q ∧
      ∀ z ∈ Degree G (d+1), T (e z - p (raw z)) - raw (q z) ∈ rel (K : Set H) := by
  have solve (z : Chain G) (hz : z ∈ Degree G (d+1)) :
      ∃ w ∈ Degree H (d+2), T (e z - p (raw z)) - raw w ∈ rel (K : Set H) := by
    apply h.clean
    · exact (Degree _ _).sub_mem (hp.degree _ _ hz) (hp.order _ (raw_degree hz))
    rw [map_sub,hp.chain]
    exact hp.solved _ (raw_degree hz) (raw_raw z)
  obtain ⟨q,hq,hm,he⟩ := solve_on_cores norm
    (h.compatible _ (commutes_sub hp.compatible hp.equiv)) solve
  refine ⟨q,⟨fun i z hz => h.degree i _ (hp.degree i z hz),?_,?_,
    h.compatible _ hp.compatible,hq,hm,?_⟩,he⟩
  · intro z
    rw [LinearMap.comp_apply,LinearMap.comp_apply,h.chain,hp.chain]
  · intro z
    rw [LinearMap.comp_apply,h.forget,hp.forget]
  intro z hz h0
  have hh := he z hz
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,h0,map_zero,sub_zero] at hh
  exact hh

def Movable (f : G →* H) (K : Subgroup H) (d : ℕ) :=
  ∀ i, 0 < i → i ≤ d → ∃ T, Move f K i T

theorem progress (norm : Normalizes f K) (diff : ∀ a, (f a)⁻¹ * g a ∈ K)
    (h : Movable f K d) : ∃ e p, Progress f g K d e p := by
  induction d with
  | zero => exact start_progress norm diff
  | succ d ih =>
    obtain ⟨e,p,hp⟩ := ih (fun i hi h' => h i hi (by omega))
    obtain ⟨T,hT⟩ := h (d+1) (Nat.succ_pos d) le_rfl
    obtain ⟨q,hq,_⟩ := next_progress norm hp hT
    exact ⟨_,q,hq⟩

#print axioms scalar_move
#print axioms start_progress
#print axioms next_progress
#print axioms progress

end WeightProof.Shear

import ShearCoinvariants

/-! A translation with nonunit scalar on fibre homology gives a
relative filling operator that is the identity after full normalization. -/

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

variable {t : H} {σ : K →* K} {c : ℚ}

def Acts (t : H) (σ : K →* K) := ∀ a : K, t⁻¹ * a.val * t = (σ a).val

theorem preserves (h : Acts t σ) :
    ∀ a ∈ (K : Set H), t⁻¹ * a * t ∈ (K : Set H) := by
  intro a ha
  have he := h ⟨a,ha⟩
  exact he.symm ▸ ((σ ⟨a,ha⟩).property : (σ ⟨a,ha⟩).val ∈ (K : Set H))

theorem translated (h : Acts t σ) (hx : x ∈ Degree H d) (hr : raw x ∈ rel (K : Set H))
    (r : H → K) (he : ∀ a : H, ∀ b : K, r (a*b.val) = r a*b) :
    N (send r (shift t x)) - push σ (N (send r x)) ∈ Boundary K d := by
  let f : H → K := σ ∘ r
  let g : H → K := r ∘ (· * t)
  have proj : N (prism f g (raw x)) = 0 := by
    refine annihilate (N.comp (prism f g)) ?_ hr
    intro a ha y
    let u : K := ⟨a,ha⟩
    have hf (v) : f (v * a) = f v * σ u := by
      change σ (r (v*u.val)) = σ (r v) * σ u
      rw [he,map_mul]
    have hg (v) : g (v * a) = g v * σ u := by
      change r (v*u.val*t) = r (v*t) * σ u
      rw [← he,← h,mul_assoc v t,mul_assoc t⁻¹,mul_inv_cancel_left,mul_assoc]
    rw [LinearMap.comp_apply,shift,prism_natural f g (· * a) (· * σ u) hf hg,N_send]
    rfl
  refine ⟨N (prism f g x),N_graded (prism_mem _ _ hx),?_⟩
  rw [bd_N,bd_eq,prism_boundary,map_sub,map_sub,proj,sub_zero]
  have h1 : N (send f x) = push σ (N (send r x)) := by
    unfold f
    rw [← send_send]
    exact N_push _ _
  rw [h1,shift,send_send]

def step (t : H) (c : ℚ) : Chain H →ₗ[ℚ] Chain H :=
  (1-c)⁻¹ • (shift t - c • LinearMap.id)

theorem step_apply (t : H) (c : ℚ) (x : Chain H) :
    step t c x = (1-c)⁻¹ • (shift t x - c • x) := rfl

theorem step_degree (t : H) (c : ℚ) (hx : x ∈ Degree H d) : step t c x ∈ Degree H d := by
  rw [step_apply]
  exact (Degree _ _).smul_mem _ ((Degree _ _).sub_mem (send_degree _ hx) ((Degree _ _).smul_mem _ hx))

theorem step_raw (t : H) (c : ℚ) (x : Chain H) :
    raw (step t c x) = step t c (raw x) := by
  simp only [step_apply,map_smul,map_sub,shift,raw_send]

theorem step_N (t : H) (hc : 1 ≠ c) (x : Chain H) : N (step t c x) = N x := by
  rw [step_apply,map_smul,map_sub,map_smul,shift,N_send,
    ← show (1-c) • N x = N x - c • N x by rw [sub_smul,one_smul],
    inv_smul_smul₀ (sub_ne_zero.mpr hc)]

theorem step_rel (h : Acts t σ) (hx : x ∈ rel (K : Set H)) (c : ℚ) :
    step t c x ∈ rel (K : Set H) := by
  rw [step_apply]
  exact (rel _).smul_mem _ ((rel _).sub_mem (stable hx (preserves h)) ((rel _).smul_mem _ hx))

def ScalarAt (σ : K →* K) (d : ℕ) (c : ℚ) :=
  ∀ z ∈ Cycle K d, push σ z - c • z ∈ Boundary K d

theorem step_fill (h : Acts t σ) (hs : ScalarAt σ d c)
    (hx : x ∈ Degree H d) (hr : raw x ∈ rel (K : Set H)) :
    ∃ y ∈ Degree H (d+1), step t c x - raw y ∈ rel (K : Set H) := by
  obtain ⟨r,he⟩ := transport_retraction K
  refine projected_fill (step_degree t c hx) (by rw [step_raw];exact step_rel h hr c) r he ?_
  have hw := (Boundary _ _).add_mem (translated h hx hr r he) (hs _ (projected_cycle hx hr r he))
  rw [sub_add_sub_cancel] at hw
  simp only [step_apply,map_smul,map_sub]
  exact (Boundary _ _).smul_mem _ hw

#print axioms preserves
#print axioms translated
#print axioms step_apply
#print axioms step_degree
#print axioms step_raw
#print axioms step_N
#print axioms step_rel
#print axioms step_fill

end WeightProof.Shear

import PassFinish

/-!
Extract the quotient cocycle and the evaluation on relative boundaries.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pass

variable {G P H J : Type} [Group G] [Group P] [Group H] [Group J]
    {π : G →* P} {d p q : ℕ}


variable {h g u c : Box G P} {b : Box P P}


variable {D : Copies π} {i j n : ℕ} {A : Set (Box G P)}

variable {ℓ : Hom π.ker d →ₗ[ℚ] ℚ}
variable {f : Form G} {w : Form P}

structure Residue (π : G →* P) (d : ℕ) (ℓ : Hom π.ker d →ₗ[ℚ] ℚ)
    (f : Form G) (w : Form P) : Prop where
  top : Global f
  onKernel : ∀ x : Cycle π.ker d, f (push π.ker.subtype x.val) = ℓ (cl d x)
  basic : Global w
  closed : Closed (d+1) w
  edge : ∀ x ∈ Degree G (d+1), w (push π x) = f (raw x)

theorem lift_via (hs : Function.Surjective π) (x : Chain P) :
    push π (send (Function.surjInv hs) x) = x := by
  change send π _ = _
  rw [send_send,show (π ∘ Function.surjInv hs) = id from funext (Function.surjInv_eq hs),send_id]

theorem quotient_form (hs : Function.Surjective π) (hf : Extends π d ℓ f) :
    ∃ w : Form P, Residue π d ℓ f w := by
  let r := Function.surjInv hs
  let w := ((f.comp raw).comp (send r)).comp (portion (d+1))
  have he (x) (hx : x ∈ Degree G (d+1)) : w (push π x) = f (raw x) := by
    have hh := hf.2.2 _ ((Degree G _).sub_mem (send_degree r (send_degree π hx)) hx)
      (by change push π (send r (push π x) - x) = 0; rw [map_sub,lift_via hs,sub_self])
    rw [map_sub,map_sub,sub_eq_zero] at hh
    simp only [w,LinearMap.comp_apply,portion_eq (show push π x ∈ Degree P (d+1)
      from send_degree _ hx)]
    exact hh
  refine ⟨w,hf.1,hf.2.1,?_,?_,he⟩
  · intro a x
    obtain ⟨g,rfl⟩ := hs a
    have hw (y) : w (portion (d+1) y) = w y := by
      simp only [w,LinearMap.comp_apply,portion_eq (portion_mem (d+1) y)]
    rw [← hw x,← hw (shift (π g) x),portion_shift]
    let t := send r (portion (d+1) x)
    have ht : t ∈ Degree G (d+1) := send_degree _ (portion_mem _ _)
    have hp : push π t = portion (d+1) x := lift_via hs _
    rw [← hp,← push_shift,he (shift g t) (send_degree _ ht),he _ ht,
      show raw (shift g t) = shift g (raw t) from raw_send _ _,hf.1]
  intro y hy
  have hh : raw (send r y) ∈ Degree G (d+1) := raw_degree (send_degree _ hy)
  have he' := he _ hh
  rw [raw_raw,map_zero,← raw_push,lift_via hs] at he'
  exact he'

theorem residue_exists (hs : Function.Surjective π) (hq : Quiet π) (hl : LinearOnCopies D ℓ) :
    ∃ f w, Residue π d ℓ f w := by
  obtain ⟨f,hf⟩ := transgress hs hq hl
  obtain ⟨w,hw⟩ := quotient_form hs hf
  exact ⟨f,w,hw⟩

theorem global_boundary {φ : Form H} (he : Global φ) (hc : Closed d φ)
    {x : Chain H} (hx : x ∈ Boundary H d) : φ x = 0 := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [bd_eq,global_N he]
  exact hc y (graded_le hy)

#print axioms lift_via
#print axioms quotient_form
#print axioms residue_exists
#print axioms global_boundary

end WeightProof.Pass

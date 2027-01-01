import PassMiddle

/-!
A functional on kernel homology starts the construction. Its translates agree on every relative cycle.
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




variable {ℓ : Hom π.ker d →ₗ[ℚ] ℚ}

structure Carries (π : G →* P) (d : ℕ) (ℓ : Hom π.ker d →ₗ[ℚ] ℚ)
    (u : Box G P) : Prop where
  equiv : EquivBox π u
  closed : VClosed 0 d u
  value : ∀ x : Cycle π.ker d, u (one (tip 1)) (push π.ker.subtype x.val) = ℓ (cl d x)

def Seed (π : G →* P) (d : ℕ) (ℓ : Hom π.ker d →ₗ[ℚ] ℚ) : Set (Box G P) :=
  {h | ∃ u, Carries π d ℓ u ∧ u.comp raw = h}

theorem retract_id (K : Subgroup G) :
    ∃ r : G → K, (∀ a : G, ∀ b : K, r (a*b.val) = r a * b) ∧ (r ∘ K.subtype) = id := by
  obtain ⟨r,hr⟩ := transport_retraction K
  refine ⟨fun a => (r 1)⁻¹ * r a,fun a b => by dsimp only; rw [hr,mul_assoc],?_⟩
  funext b
  change (r 1)⁻¹ * r b.val = b
  have he := hr 1 b
  rw [one_mul] at he
  rw [he,inv_mul_cancel_left]

theorem start_seed (hs : Function.Surjective π) (ℓ : Hom π.ker d →ₗ[ℚ] ℚ) :
    (Seed π d ℓ).Nonempty := by
  obtain ⟨r,hr,hi⟩ := retract_id π.ker
  obtain ⟨b,hb⟩ := (ℓ.comp (cl d)).exists_extend
  have he (x : Cycle π.ker d) : b x.val = ℓ (cl d x) := LinearMap.congr_fun hb x
  let f : Form G := (b.comp N).comp (send r)
  have hf : Fixed π.ker f := by
    intro a ha x
    have hg : r ∘ (· * a) = (· * (⟨a,ha⟩ : π.ker)) ∘ r := funext (fun z => hr z ⟨a,ha⟩)
    simp only [f,shift,LinearMap.comp_apply,send_send,hg]
    rw [← send_send,N_send]
  have hc : Closed d f := by
    intro x hx
    have hv : bd (send r x) ∈ Boundary π.ker d :=
      ⟨_,N_graded (send_degree _ hx),bd_N _⟩
    have ht := he ⟨_,boundary_le hv⟩
    rw [(cl_zero _ _).mpr hv,map_zero] at ht
    change b (N (send r (raw x))) = 0
    rw [← raw_send,← bd_eq]
    exact ht
  let u := fan hs (fun _ => f)
  refine ⟨_,u,⟨fan_equiv hs (fun _ => hf),fan_closed hs (fun _ => hc),?_⟩,rfl⟩
  intro x
  have ha : Function.surjInv hs (tip (1:P)).head⁻¹ ∈ π.ker := by
    change π (Function.surjInv hs (1:P)⁻¹) = 1
    rw [Function.surjInv_eq hs,inv_one]
  rw [show u = fan hs (fun _ => f) from rfl,fan_one,hf _ ha]
  change b (N (send r (send π.ker.subtype x.val))) = ℓ (cl d x)
  rw [send_send,hi,send_id,N_eq x.prop.1,he]

theorem seed_integrable (hs : Function.Surjective π) (hq : Quiet π)
    (hh : h ∈ Seed π d ℓ) : Integrable π 1 d h := by
  obtain ⟨u,hu,rfl⟩ := hh
  refine primitive hs (hco hu.equiv) ?_
  intro y hy x hx he
  have hn := normalize hs hq hu.equiv hu.closed (raw_degree hy) (x := x) ⟨hx,he⟩
  have h0 : N (raw y) = 0 := by
    rw [expand y]
    simp only [map_sum,map_smul]
    refine Finset.sum_eq_zero fun s hm => ?_
    have hl : s.len = 1 := (Finsupp.mem_supported _ _).mp hy hm
    cases s with
    | tip => simp [len] at hl
    | add a t =>
      cases t with
      | add => simp [len] at hl
      | tip b =>
        rw [← cone_one,raw_cone,raw_zero (one_mem_degree rfl),map_zero,sub_zero,
          ε_one,aug,Int.cast_one,one_smul,map_sub,N_one,N_one]
        simp [core,tag,map,head]
  rw [LinearMap.comp_apply,← hn,h0,map_zero,LinearMap.zero_apply]

#print axioms retract_id
#print axioms start_seed
#print axioms seed_integrable

end WeightProof.Pass

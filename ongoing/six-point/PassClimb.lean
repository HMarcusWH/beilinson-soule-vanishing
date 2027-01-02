import PassScale
import PassSolve

/-!
Iterating the mixed step reaches degree zero after exactly q vertical integrations.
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


def Next (π : G →* P) (p q : ℕ) (A : Set (Box G P)) := {w : Box G P |
  ∃ h ∈ A, ∃ u : Box G P, EquivBox π u ∧
    (∀ y ∈ Degree P p, ∀ x ∈ Degree G q, u y (raw x) = h y x) ∧ u.comp raw = w}

theorem next_prepared (ha : Prepared π D p (q+1) A)
    (hi : ∃ h ∈ A, Integrable π p (q+1) h) :
    Prepared π D (p+1) q (Next π p (q+1) A) := by
  constructor
  · obtain ⟨h,hh,u,he,hu⟩ := hi
    exact ⟨_,h,hh,u,he,hu,rfl⟩
  · rintro _ ⟨h,hh,u,he,hu,rfl⟩
    exact hco he
  · rintro _ ⟨h,hh,u,he,hu,rfl⟩ y _ x _
    rw [LinearMap.comp_apply,raw_raw,map_zero,LinearMap.zero_apply]
  · rintro _ ⟨h,hh,u,he,hu,rfl⟩
    exact lift_closed (ha.left h hh) hu
  · rintro _ ⟨h,hh,u,he,hu,rfl⟩ i hi
    exact ⟨_,ha.stable h hh _ hi,_,trim_equiv D i he,trim_integrate D i hu,(trim_face D i u).symm⟩

theorem next_modifiable (π : G →* P) (p q : ℕ) (A : Set (Box G P)) :
    Modifiable π p q (Next π p (q+1) A) := by
  rintro _ ⟨h,hh,u,he,hu,rfl⟩ c hc hv
  refine ⟨h,hh,u-c,sub he hc,?_,rfl⟩
  intro y hy x hx
  rw [LinearMap.sub_apply,LinearMap.sub_apply,hu y hy x hx,hv y hy x hx,sub_zero]

theorem some_integrable (hs : Function.Surjective π) (hq : Quiet π)
    (hr : 0 < q) (ha : Prepared π D (p+1) q A) (hm : Modifiable π p q A) :
    ∃ h ∈ A, Integrable π (p+1) q h := by
  obtain ⟨h,hh,ht⟩ := remove_pairs hs hq ha (p+1+q)
  have he := ha.act h hh
  have hv := ha.right h hh
  have hz := pair_test hs hq he hv (ha.left h hh) (by omega) (by omega) ht
  obtain ⟨c,hc,hc',hk⟩ := modify hs hq he hv hz
  exact ⟨_,hm h hh c hc hc',primitive hs (sub he (hco hc)) hk⟩

theorem solve (hs : Function.Surjective π) (hq : Quiet π)
    (ha : Prepared π D (p+1) q A)
    (hi : 0 < q → ∃ h ∈ A, Integrable π (p+1) q h) :
    ∃ h ∈ A, Solved π (p+1) q h := by
  induction q generalizing p A with
  | zero =>
    obtain ⟨h,hh⟩ := ha.start
    exact ⟨h,hh,solved_zero (ha.act _ hh) (ha.right _ hh) hs⟩
  | succ q ih =>
    have h' := next_prepared ha (hi (by omega))
    obtain ⟨_,⟨h,hh,u,he,hu,rfl⟩,hw⟩ :=
      ih h' (fun hr => some_integrable hs hq hr h' (next_modifiable π (p+1) q A))
    exact ⟨h,hh,correct he hu hw⟩

#print axioms next_prepared
#print axioms next_modifiable
#print axioms some_integrable
#print axioms solve

end WeightProof.Pass

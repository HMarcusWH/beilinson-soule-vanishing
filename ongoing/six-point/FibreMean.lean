import AnchorVirtual

/-!
Finite-kernel descent on tuples. Average over a fibre using the left
kernel action, so right translations preserve the averaging law.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open WeightProof.Cone

namespace WeightProof.Fibre

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {φ : H →* G} [Fintype φ.ker]
  {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]


def mean (h : Function.Surjective φ) (a : G) (f : H → V) :=
  (Fintype.card φ.ker : ℚ)⁻¹ • ∑ k : φ.ker, f (k.val * (h a).choose)

theorem map_mean (h : Function.Surjective φ) (a : G) (f : H → V) (l : V →ₗ[ℚ] W) :
    l (mean h a f) = mean h a (fun x => l (f x)) := by rw [mean,mean,map_smul,map_sum]

theorem mean_as (h : Function.Surjective φ) (a : G) (f : H → V) {b : H} (hb : φ b = a) :
    mean h a f = (Fintype.card φ.ker : ℚ)⁻¹ • ∑ k : φ.ker, f (k.val * b) := by
  let c : φ.ker := ⟨(h a).choose*b⁻¹,show φ _ = 1 by rw [map_mul,map_inv,hb,
    (h a).choose_spec,mul_inv_cancel]⟩
  have he := Equiv.sum_comp (Equiv.mulRight c) (fun k : φ.ker => f (k.val*b))
  rw [mean,← he]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun k _ => ?_)
  change f _ = f (k.val * ((h a).choose*b⁻¹) * b)
  rw [mul_assoc,inv_mul_cancel_right]

theorem mean_const (h : Function.Surjective φ) (a : G) (v : V) :
    mean h a (fun _ => v) = v := by
  have ne : (Fintype.card φ.ker : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mean,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ ne]

theorem mean_congr (h : Function.Surjective φ) (a : G) {f g : H → V}
    (e : ∀ b, φ b = a → f b = g b) : mean h a f = mean h a g := by
  rw [mean,mean]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun k _ => e _ ?_)
  rw [map_mul,show φ k.val = 1 from k.property,one_mul,(h a).choose_spec]

theorem mean_right (h : Function.Surjective φ) (a : G) (b : H) (f : H → V) :
    mean h (a * φ b) f = mean h a (fun u => f (u*b)) := by
  have he : φ ((h a).choose * b) = a * φ b := by rw [map_mul,(h a).choose_spec]
  rw [mean_as h _ _ he,mean]
  simp only [mul_assoc]

theorem mean_degree (h : Function.Surjective φ) (a : G) (f : H → Chain H)
    (e : ∀ b, f b ∈ Degree H d) : mean h a f ∈ Degree H d :=
  (Degree H d).smul_mem _ ((Degree H d).sum_mem fun _ _ => e _)

theorem mean_count (h : Function.Surjective φ) (a : G) (f : H → Chain H) (m : ℕ)
    (e : ∀ b, (f b).support.card ≤ m) :
    (mean h a f).support.card ≤ Fintype.card φ.ker * m := by
  rw [← Finset.card_univ]
  exact (Finset.card_le_card Finsupp.support_smul).trans (sum_bound _ _ _ fun k _ => e _)

#print axioms map_mean
#print axioms mean_as
#print axioms mean_const
#print axioms mean_congr
#print axioms mean_right
#print axioms mean_degree
#print axioms mean_count

end WeightProof.Fibre

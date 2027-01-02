import BasesMixed

/-!
Independent averaging at the individual vertices preserves the cochain differential.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Bases

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


variable {S : Subgroup G} [Fintype S] {h g : List G → ℚ}

def meanAt (A : Type) [Fintype A] : (A → ℚ) →ₗ[ℚ] ℚ where
  toFun f := (Fintype.card A : ℚ)⁻¹ * ∑ a, f a
  map_add' f g := by simp [Finset.sum_add_distrib,mul_add]
  map_smul' c f := by simp [← Finset.mul_sum,mul_left_comm]

theorem mean_const (A : Type) [Fintype A] [Nonempty A] (c : ℚ) :
    meanAt A (fun _ => c) = c := by
  have hn : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change _ * ∑ _ : A, c = c
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hn]

theorem mean_rotate {A : Type} [Group A] [Fintype A] (f : A → ℚ) (a : A) :
    meanAt A (fun x => f (x*a)) = meanAt A f :=
  congrArg ((Fintype.card A : ℚ)⁻¹ * ·)
    (Fintype.sum_equiv (Equiv.mulRight a) (fun x => f (x*a)) f (fun _ => rfl))

def mix (S : Subgroup G) [Fintype S] (f : List G → ℚ) : List G → ℚ
  | [] => f []
  | a::K => meanAt S fun t => mix S (fun L => f (t.val*a::L)) K

theorem mix_sub (S : Subgroup G) [Fintype S] (f g : List G → ℚ) (K : List G) :
    mix S (fun L => f L - g L) K = mix S f K - mix S g K := by
  induction K generalizing f g with
  | nil => rfl
  | cons a K ih =>
    rw [mix,mix,mix,← map_sub]
    exact congrArg (meanAt S) (funext fun _ => ih _ _)

omit [Group G] in
theorem faces_mean {A : Type} [Fintype A] (f : A → List G → ℚ) (L : List G) :
    meanAt A (fun t => faces (f t) L) = faces (fun K => meanAt A (fun t => f t K)) L := by
  induction L generalizing f with
  | nil => exact map_zero _
  | cons x L ih =>
    rw [faces,← ih (fun t K => f t (x::K)),← map_sub]
    rfl

theorem mix_faces (S : Subgroup G) [Fintype S] (f : List G → ℚ) (K : List G) :
    mix S (faces f) K = faces (mix S f) K := by
  induction K generalizing f with
  | nil => rfl
  | cons a K ih =>
    have he : (fun J => mix S f (a::J)) = (fun J => meanAt S (fun t => mix S (fun E => f (t.val*a::E)) J)) := rfl
    rw [mix,faces,he,← faces_mean (fun t : S => mix S (fun J => f (t.val*a::J))) K,
      ← mean_const S (mix S f K),← map_sub]
    apply congrArg (meanAt S)
    ext t
    change mix S (fun L => f L - faces (fun R => f (t.val*a::R)) L) K =
      mix S f K - faces (mix S (fun R => f (t.val*a::R))) K
    rw [mix_sub,ih]

#print axioms mean_const
#print axioms mean_rotate
#print axioms mix_sub
#print axioms faces_mean
#print axioms mix_faces

end WeightProof.Bases

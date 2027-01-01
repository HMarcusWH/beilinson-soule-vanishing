import BasesBlocks

/-!
An unordered signed basis at each vertex, modulo a simultaneous change of coordinates.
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


def Related (S : Subgroup G) (f g : I → G) :=
  ∃ a : G, ∀ i, ∃ t ∈ S, f i * a = t * g i

variable {S : Subgroup G} {f g h : I → G}

theorem related_self (S : Subgroup G) (f : I → G) : Related S f f :=
  ⟨1,fun i => ⟨1,S.one_mem,by simp⟩⟩

theorem related_symm (e : Related S f g) : Related S g f := by
  obtain ⟨a,ha⟩ := e
  refine ⟨a⁻¹,fun i => ?_⟩
  obtain ⟨t,ht,he⟩ := ha i
  exact ⟨t⁻¹,S.inv_mem ht,by rw [eq_inv_mul_iff_mul_eq,← mul_assoc,← he,mul_inv_cancel_right]⟩

theorem related_trans (e : Related S f g) (e' : Related S g h) : Related S f h := by
  obtain ⟨a,ha⟩ := e
  obtain ⟨b,hb⟩ := e'
  refine ⟨a*b,fun i => ?_⟩
  obtain ⟨t,ht,he⟩ := ha i
  obtain ⟨u,hu,hh⟩ := hb i
  exact ⟨t*u,S.mul_mem ht hu,by rw [← mul_assoc,he,mul_assoc,hh,mul_assoc]⟩

theorem related_comp (e : Related S f g) (v : I' → I) : Related S (f ∘ v) (g ∘ v) := by
  obtain ⟨a,h⟩ := e
  exact ⟨a,fun i => h (v i)⟩

theorem related_map {T : Subgroup H} (e : Related S f g) (u : G →* H)
    (hu : ∀ a ∈ S, u a ∈ T) : Related T (u ∘ f) (u ∘ g) := by
  obtain ⟨a,ha⟩ := e
  refine ⟨u a,fun i => ?_⟩
  obtain ⟨t,ht,he⟩ := ha i
  exact ⟨u t,hu t ht,by simp [← map_mul,he]⟩

theorem related_place (e : Related S f g) (ha : ∃ t, ∀ i, g i = h i * t) : Related S f h := by
  obtain ⟨t,ht⟩ := ha
  exact related_trans e ⟨t⁻¹,fun i => ⟨1,S.one_mem,by rw [ht,mul_inv_cancel_right,one_mul]⟩⟩

theorem related_permute {a b : G →* Single F n} (h : Permuted a b) (x : I → G) :
    Related (signs F n) (a ∘ x) (b ∘ x) := by
  obtain ⟨t,ht,he⟩ := sign_conj (perm_symm h)
  exact ⟨t,fun i => ⟨t,ht,(he (x i)).symm⟩⟩

#print axioms related_self
#print axioms related_symm
#print axioms related_trans
#print axioms related_comp
#print axioms related_map
#print axioms related_place
#print axioms related_permute

end WeightProof.Bases

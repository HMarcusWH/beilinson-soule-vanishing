import BasesLift

/-!
Remove the values on partial inputs with one or more trivial coordinates.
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


variable {M N : Type} [CommMonoid M] [CommMonoid N]

def exclude (f : Maps M) : Maps M
  | [] => f []
  | x::L => exclude (fun K => f (x::K) - f (1::K)) L

theorem exclude_zero (L : List M) : exclude (fun _ => 0) L = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih => simpa [exclude] using ih

theorem exclude_clean (f : Maps M) : Clean (exclude f) := by
  intro L hl
  induction L generalizing f with
  | nil => simp at hl
  | cons x L ih =>
    rw [exclude]
    rcases List.mem_cons.mp hl with rfl|hs
    · simp [exclude_zero]
    exact ih _ hs

theorem exclude_fixed {f : Maps M} (h : Clean f) : exclude f = f := by
  ext L
  induction L generalizing f with
  | nil => rfl
  | cons x L ih =>
    have he (K : List M) : f (1::K) = 0 := h _ (by simp)
    simp only [exclude,he,sub_zero]
    exact ih (fun K hk => h _ (List.mem_cons_of_mem x hk))

theorem exclude_length {f : Maps M} (L : List M)
    (h : ∀ K, List.length K = L.length → f K = 0) : exclude f L = 0 := by
  induction L generalizing f with
  | nil => exact h [] rfl
  | cons x L ih =>
    rw [exclude]
    exact ih fun K hk => by rw [h _ (by simp [hk]),h _ (by simp [hk]),sub_zero]

theorem exclude_strict {f : Maps M} (hs : Strict f p) : Strict (exclude f) p := fun L hl =>
  exclude_length L (fun K hk => hs K (hk ▸ hl))

theorem exclude_sub (f g : Maps M) (L : List M) :
    exclude (fun K => f K - g K) L = exclude f L - exclude g L := by
  induction L generalizing f g with
  | nil => rfl
  | cons x L ih =>
    rw [exclude,exclude,exclude,← ih]
    exact congrArg (fun k => exclude k L) (funext fun _ => by abel)

theorem exclude_mul (a : ℚ) (f : Maps M) (L : List M) :
    exclude (fun K => a * f K) L = a * exclude f L := by
  induction L generalizing f with
  | nil => rfl
  | cons x L ih => simp only [exclude,← mul_sub,ih]

def excludeMap (M : Type) [CommMonoid M] : Maps M →ₗ[ℚ] Maps M where
  toFun := exclude
  map_add' f g := by
    ext L
    have h := exclude_sub f (fun K => 0 - g K) L
    rw [exclude_sub (fun _ => 0) g,exclude_zero] at h
    simp only [zero_sub,sub_neg_eq_add] at h
    exact h
  map_smul' c f := funext (exclude_mul c f)

theorem exclude_natural (u : M →* N) (f : Maps N) :
    excludeMap M (draw u f) = draw u (excludeMap N f) := by
  ext L
  change exclude (fun K => f (K.map u)) L = exclude f (L.map u)
  induction L generalizing f with
  | nil => rfl
  | cons x L ih =>
    simp only [exclude,List.map_cons,map_one]
    exact ih (fun K => f (u x::K) - f (1::K))

theorem exclude_up (f : Maps (Disc F d)) : exclude (up F d f) = up F d (exclude f) := by
  change excludeMap _ (up F d f) = up F d (excludeMap _ f)
  simp only [up,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,exclude_natural]

#print axioms exclude_zero
#print axioms exclude_clean
#print axioms exclude_fixed
#print axioms exclude_length
#print axioms exclude_strict
#print axioms exclude_sub
#print axioms exclude_mul
#print axioms exclude_natural
#print axioms exclude_up

end WeightProof.Bases

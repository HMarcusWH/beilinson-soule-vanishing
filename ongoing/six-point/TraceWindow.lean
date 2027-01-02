import TracePairing

/-!
A finite trace criterion and a short witness for each full matrix representation detecting a class.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.TraceWords

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]


open WeightProof.Grid Stable WeightProof.Integral

variable {q l : ℕ}


open PolyRep WeightProof.Constants WeightProof.Coefficients
open scoped Pointwise

variable [Algebra k F] {f : G →* Single F n} {g : G →* Single F m}

variable {S : Set G} {a b : ℕ}

def ConstantTraces (k : Type) [Field k] [Algebra k F] (f : G →* Single F n)
    (S : Set G) (a : ℕ) : Prop := ∀ s ∈ ball S a, Over k (f s).val.trace

theorem words_pair {c : ℕ} (ht : ConstantTraces k f S c) (hle : a+b ≤ c) :
    ∀ A ∈ words f S a, ∀ B ∈ words f S b, Over k (A*B).trace := by
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht',rfl⟩
  have he := ht _ (ball_le hle (ball_add hs ht'))
  rwa [map_mul,Units.val_mul] at he

theorem stop (h : space F f S a = ⊤)
    (ht : ConstantTraces k f S (2*a+1)) : Level k f S a := by
  apply Submodule.span_le.mpr
  intro X hx
  exact shrink h (words_pair ht (a := a) (b := a) (by omega))
    (words_pair ht (a := a+1) (b := a) (by omega) _ hx)

theorem short_bound (hn : 0 < n) (hs : S.Finite) (hg : Subgroup.closure S = ⊤)
    (hf : Full f) (ht : ConstantTraces k f S (2*(n*n)-1)) :
    Limited k f := by
  have hpos : 0 < n*n := Nat.mul_pos hn hn
  rw [show 2*(n*n)-1 = 2*(n*n-1)+1 by omega] at ht
  exact limited hs hg (stop (short_full hn hs hg hf) ht)

theorem short_witness [IsAlgClosed k] (hk : Vanishes k q d) (hd : 0 < d)
    (hn : 0 < n) (hs : S.Finite) (hg : Subgroup.closure S = ⊤) (hf : Full f)
    (x : Hom G d) (hx : detect q f x ≠ 0) :
    ∃ t ∈ ball S (2*(n*n)-1), ¬ Over k (f t).val.trace := by
  by_contra! hh
  exact hx (vanishes (short_bound hn hs hg hf (k := k) hh) hd hk x)

#print axioms words_pair
#print axioms stop
#print axioms short_bound
#print axioms short_witness

end WeightProof.TraceWords

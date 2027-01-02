import TraceGrowth

/-!
Short traces detect scalar descent by projecting linear combinations over the large field to the smaller field.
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

def Full (f : G →* Single F n) : Prop :=
  Submodule.span F (Set.range fun t => (f t).val) = ⊤

def Over (k : Type) [Field k] [Algebra k F] (x : F) : Prop :=
  ∃ r : k, algebraMap k F r = x

theorem short_full (hn : 0 < n) (hs : S.Finite) (hg : Subgroup.closure S = ⊤)
    (hf : Full f) : space F f S (n*n-1) = ⊤ := by
  apply top_unique
  rw [← (show Submodule.span F (Set.range fun t => (f t).val) = ⊤ from hf)]
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  exact reached hg (stable hn hs) s

theorem force_equal {T : Set (Mat F n)} (hs : Submodule.span F T = ⊤)
    {A B : Mat F n} (he : ∀ X ∈ T, (A*X).trace = (B*X).trace) : A = B := by
  have hh (X : Mat F n) : (A*X).trace = (B*X).trace := by
    have hx : X ∈ Submodule.span F T := by rw [hs]; trivial
    induction hx using Submodule.span_induction with
    | mem x h => exact he _ h
    | zero => rw [Matrix.mul_zero,Matrix.mul_zero]
    | add x y _ _ u v => rw [Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,u,v]
    | smul a x _ u => rw [Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul,u]
  ext i j
  simpa only [trace_mul_single,MulOpposite.op_one,one_smul] using hh (Matrix.single j i 1)

theorem shrink {T : Set (Mat F n)} (hs : Submodule.span F T = ⊤)
    (ht : ∀ A ∈ T, ∀ B ∈ T, Over k (A*B).trace) {X : Mat F n}
    (hx : ∀ B ∈ T, Over k (X*B).trace) : X ∈ Submodule.span k T := by
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1:F) ≠ 0)
  have he {A : Mat F n} (ha : A ∈ Submodule.span F T) :
      ∀ c : F, ∃ Y ∈ Submodule.span k T,
        ∀ B ∈ T, u (c * (A*B).trace) • (1:F) = (Y*B).trace := by
    induction ha using Submodule.span_induction with
    | zero => exact fun _ => ⟨0,Submodule.zero_mem _,fun _ _ => by simp⟩
    | add x y _ _ i j =>
      intro c
      obtain ⟨p,hp,ep⟩ := i c
      obtain ⟨q,hq,eq⟩ := j c
      refine ⟨p+q,Submodule.add_mem _ hp hq,fun B hb => ?_⟩
      rw [Matrix.add_mul,trace_add,mul_add,map_add,add_smul,ep B hb,eq B hb,
        Matrix.add_mul,trace_add]
    | smul a x _ i =>
      intro c
      obtain ⟨p,hp,ep⟩ := i (c*a)
      refine ⟨p,hp,fun B hb => ?_⟩
      rw [Matrix.smul_mul,trace_smul,smul_eq_mul,← mul_assoc,ep B hb]
    | mem A hA =>
      intro c
      refine ⟨u c • A,Submodule.smul_mem _ _ (Submodule.subset_span hA),fun B hb => ?_⟩
      obtain ⟨r,hr⟩ := ht A hA B hb
      rw [Matrix.smul_mul,trace_smul,← hr,mul_comm c,← Algebra.smul_def,map_smul]
      simp only [smul_eq_mul,Algebra.smul_def,map_mul,one_mul,mul_comm]
  obtain ⟨Y,hy,hY⟩ := he (A := X) (by rw [hs]; trivial) 1
  suffices X = Y by rwa [this]
  apply force_equal hs
  intro B hb
  obtain ⟨r,hr⟩ := hx B hb
  rw [← hY B hb,one_mul,← hr]
  have hr' : algebraMap k F r = r • (1:F) := by rw [Algebra.smul_def,mul_one]
  rw [hr',map_smul,hu,smul_eq_mul,mul_one]

#print axioms short_full
#print axioms force_equal
#print axioms shrink

end WeightProof.TraceWords

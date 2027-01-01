import TraceRoots

/-!
The short-word eigenvalue condition bounds the coefficient space of every block.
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

theorem split_roots {f g : G →* Single F (n+m)} (b : Single F (n+m))
    (he : ∀ t, b * f t = g t * b) (h : Preserves g)
    (ht : ConstantRoots k f S a) :
    ConstantRoots k (leftBlock h).toHomUnits S a ∧
      ConstantRoots k (rightBlock h).toHomUnits S a := by
  have hh (t) (ht' : t ∈ ball S a) := ht t ht'
  simp only [conjugate_poly b he,blocks_poly h,
    Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
      (Matrix.charpoly_monic _).ne_zero),Multiset.mem_add] at hh
  exact ⟨fun t hu x hx => hh t hu x (Or.inl hx),fun t hu x hx => hh t hu x (Or.inr hx)⟩

theorem fewer (h : ConstantRoots k f S b) (ha : a ≤ b) : ConstantRoots k f S a :=
  fun t ht => h t (ball_le ha ht)

theorem zero_rank (k : Type) [Field k] [Algebra k F] (f : G →* Single F 0) :
    Limited k f :=
  ⟨⊥,Submodule.fg_bot,fun _ i => Fin.elim0 i⟩

theorem root_bound [IsAlgClosed F] (hs : S.Finite) (hg : Subgroup.closure S = ⊤)
    (ht : ConstantRoots k f S (2*(n*n)-1)) :
    Limited k f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact zero_rank k f
    have hn : 0 < n := by omega
    rcases full_or_split hn f with hf | ⟨m,t,rfl,hm,hp,g,b,he,h,_,_⟩
    · exact short_bound hn hs hg hf (traces hn ht)
    obtain ⟨hl,hr⟩ := split_roots b he h ht
    apply Coefficients.conjugate b he
    apply extension h (Group.fg_iff.mpr ⟨_,hg,hs⟩)
    · apply ih m (by omega)
      exact fewer hl (Nat.sub_le_sub_right (Nat.mul_le_mul_left _
        (Nat.mul_le_mul (by omega) (by omega))) _)
    · apply ih t (by omega)
      exact fewer hr (Nat.sub_le_sub_right (Nat.mul_le_mul_left _
        (Nat.mul_le_mul (by omega) (by omega))) _)

#print axioms split_roots
#print axioms fewer
#print axioms zero_rank
#print axioms root_bound

end WeightProof.TraceWords

import TraceSupport

/-!
Every detecting matched pair gives a word of bounded length outside all its finite panels.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Horn

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


open WeightProof.ConfigK

open WeightProof.TraceWords
variable {a b : ListAt F n (d+1)} {u : Fin (d+2) → Single F n}

def localGroups (a : ListAt F n (d+1)) (u : Fin (d+2) → Single F n) (i : Fin (d+1)) :=
  (panels a i).comap (normalized u).subtype

theorem finite_local (a : ListAt F n (d+1)) (u : Fin (d+2) → Single F n) (i : Fin (d+1)) :
    Finite (localGroups a u i) := by
  let : Finite (panels a i) := finite_panels a i
  exact Cofactor.finite_pull (normalized u).subtype_injective (panels a i)

theorem covered (h : ∀ i, Carries a b i (u i)) :
    Set.range (moveAt u) ⊆ Cofactor.moves (localGroups a u) := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := normalized_move (h i.succ) (h 0)
  exact ⟨j,hj⟩

theorem witness [IsAlgClosed F] {K : Type} [Field K] [IsAlgClosed K] [Algebra K F]
    (ha : Vanishes K q (d+1)) (h : ∀ i, Carries a b i (u i)) (hf : Fails q ⟨n,a,b⟩) :
    ∃ t ∈ ball (Set.range (moveAt u)) (2*(n*n)-1), t ∉ ball (Set.range (moveAt u)) d ∧
      (∀ j, t ∉ localGroups a u j) ∧ ∃ x ∈ t.val.val.charpoly.roots, ¬ IsIntegral K x := by
  obtain ⟨t,ht,x,hx,hne⟩ := root_survivor ha h hf
  refine ⟨t,ht,fun hshort => ?_,fun j hj => ?_,x,hx,hne⟩
  · exact hne (short_integral K (finite_local a u) (covered h)
      (Nat.lt_succ_self d) (normalized u).subtype t hshort x hx)
  · let : Finite (localGroups a u j) := finite_local a u j
    exact hne (finite_eigen K (f := (normalized u).subtype) (L := localGroups a u j)
      (t := t) hj hx)

#print axioms finite_local
#print axioms covered
#print axioms witness

end WeightProof.Horn

import HornTerminal

/-!
Simultaneously realize all face identifications in a single finite rank.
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

abbrev ListAt (F : Type) [Field F] (n d : ℕ) := Fin (d+1) → Single F n

def Paired (a b : ListAt F n (d+1)) : Prop :=
  ∀ i : Fin (d+2), Related (signs F n) (a ∘ i.succAbove) (b ∘ i.succAbove)

theorem paired_matched {a b : ListAt F n (d+1)} (h : Paired a b) :
    Matched (row a) (row b) := fun i => row_related (h i)

theorem same_rank (a b : Disc F (d+1)) (h : Matched a b) :
    ∃ (n : ℕ) (u v : ListAt F n (d+1)), row u = a ∧ row v = b ∧ Paired u v := by
  obtain ⟨n,u,rfl⟩ := row_exists a
  obtain ⟨m,v,rfl⟩ := row_exists b
  have he (i : Fin (d+2)) : Agrees (⟨n,u ∘ i.succAbove⟩ : Pack F (Fin (d+1)))
      ⟨m,v ∘ i.succAbove⟩ := showAt_iff.mp (h i)
  choose r hu hv e using he
  let k := Finset.univ.sup r
  have hk (i) : r i ≤ k := Finset.le_sup (f := r) (Finset.mem_univ _)
  have hn : n ≤ k := (hu 0).trans (hk 0)
  have hm : m ≤ k := (hv 0).trans (hk 0)
  exact ⟨k,SquareGL.pad F hn ∘ u,SquareGL.pad F hm ∘ v,row_pad u hn,row_pad v hm,
    fun i => agree_more (e i) (hk i)⟩

theorem pair_class (x : homology F d) :
    ∃ (k n : ℕ) (a b : ListAt F n (d+1)), 0 < k ∧ Paired a b ∧
      (output F (d+1)).mkQ (letter (row a) - letter (row b)) = (k:ℚ) • x.val := by
  obtain ⟨k,a,b,hk,h,he⟩ := matched_class x
  obtain ⟨n,u,v,rfl,rfl,hp⟩ := same_rank a b h
  exact ⟨k,n,u,v,hk,hp,he⟩

#print axioms paired_matched
#print axioms same_rank
#print axioms pair_class

end WeightProof.Horn

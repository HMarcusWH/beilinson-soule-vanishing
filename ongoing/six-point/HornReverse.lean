import HornOrbit

/-!
An extension forces the enlarged face maps into one coset of a conjugate signed permutation group.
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

def partialList (a : ListAt F n (d+2)) : ListAt F n (d+1) := a ∘ Fin.castSucc

theorem end_row (a : ListAt F n (d+2)) :
    endFace F (d+1) (row a) = row (partialList a) := by
  rw [endFace,side,select_row,Fin.succAbove_last]
  rfl

theorem along_rank (s t : Disc F (d+2)) (h : Along s t) :
    ∃ (n : ℕ) (u v : ListAt F n (d+2)), row u = s ∧ row v = t ∧
      ∀ i : Fin (d+2), Related (signs F n) (u ∘ i.castSucc.succAbove) (v ∘ i.castSucc.succAbove) := by
  obtain ⟨n,u,rfl⟩ := row_exists s
  obtain ⟨m,v,rfl⟩ := row_exists t
  have he (i : Fin (d+2)) : Agrees (⟨n,u ∘ i.castSucc.succAbove⟩ : Pack F (Fin (d+2)))
      ⟨m,v ∘ i.castSucc.succAbove⟩ := showAt_iff.mp (h i.castSucc i.isLt)
  choose r hu hv e using he
  let k := Finset.univ.sup r
  have hk (i) : r i ≤ k := Finset.le_sup (f := r) (Finset.mem_univ _)
  have hn : n ≤ k := (hu 0).trans (hk 0)
  have hm : m ≤ k := (hv 0).trans (hk 0)
  exact ⟨k,SquareGL.pad F hn ∘ u,SquareGL.pad F hm ∘ v,row_pad u hn,row_pad v hm,
    fun i => agree_more (e i) (hk i)⟩

theorem along_moves {a b : ListAt F n (d+2)}
    (h : ∀ i : Fin (d+2), Related (signs F n) (a ∘ i.castSucc.succAbove) (b ∘ i.castSucc.succAbove)) :
    FiniteMoves (partialList a) (partialList b) := by
  let L := a (Fin.last (d+2))
  let R := b (Fin.last (d+2))
  let f := (MulAut.conj L⁻¹).toMonoidHom.comp (signs F n).subtype
  let _ := signs_finite F n
  refine ⟨signs F n,inferInstance,Fintype.ofFinite _,f,L⁻¹*R,fun i => ?_⟩
  obtain ⟨g,hg⟩ := h i
  obtain ⟨t,ht,he⟩ := hg (Fin.last (d+1))
  simp only [Function.comp_apply,final_vertex] at he
  change L*g = t*R at he
  refine ⟨⟨t,ht⟩,?_⟩
  have hv : f ⟨t,ht⟩ * (L⁻¹*R) = g := by
    change L⁻¹*t*(L⁻¹)⁻¹*(L⁻¹*R) = g
    rw [inv_inv,mul_assoc,mul_inv_cancel_left,mul_assoc,← he,inv_mul_cancel_left]
  rw [hv]
  intro j
  have hm := hg j.castSucc
  simp only [Function.comp_apply,past] at hm
  exact hm

#print axioms end_row
#print axioms along_rank
#print axioms along_moves

end WeightProof.Horn

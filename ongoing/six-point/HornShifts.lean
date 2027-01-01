import HornRead

/-!
Realize a coset of possible face identifications on finite signed sheets.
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

abbrev Labels (F : Type) [Field F] (n d : ℕ) := Fin (d+1) → signs F n

def Tracks (U : Subgroup (Single F n)) (a b : ListAt F n (d+1)) : Prop :=
  ∃ v, ∀ i, ∃ t ∈ U, Carries a b i (t * v)

def signedSheet (a : ListAt F n d) (v : Single F n) (s : Labels F n d) : ListAt F n d :=
  fun i => (s i).val * a i * v

theorem signed_row (a : ListAt F n d) (v : Single F n) (s : Labels F n d) :
    row (signedSheet a v s) = row a := by
  apply row_related
  exact ⟨v⁻¹,fun i => ⟨_,(s i).prop,mul_inv_cancel_right _ _⟩⟩

theorem read_signed (a : ListAt F n d) (v : Single F n) :
    reading (MonoidHom.id _) (signedSheet a v) =
      (Fintype.card (Labels F n d) : ℚ) • letter (row a) := by
  change (∑ s, letter (row (signedSheet a v s))) = _
  simp only [signed_row,Finset.sum_const,
    Finset.card_univ,Nat.cast_smul_eq_nsmul]

theorem signed_across {a b : ListAt F n (d+1)} {v t : Single F n}
    {U : Subgroup (Single F n)} {i : Fin (d+2)}
    (ht : t ∈ U) (hc : Carries a b i (t*v)) :
    Across U (fun s => signedSheet a 1 s ∘ i.succAbove)
      (fun s => signedSheet b v⁻¹ s ∘ i.succAbove) := by
  choose p hp he using hc
  let c : Labels F n (d+1) :=
    i.insertNth (α := fun _ => signs F n) 1 (fun j => ⟨p j,hp j⟩)
  refine ⟨Equiv.mulRight c,fun s => ⟨t,ht,fun j => ?_⟩⟩
  have hh : (c (i.succAbove j)).val = p j := by simp [c]
  simp only [Function.comp_apply,signedSheet,Equiv.coe_mulRight,Pi.mul_apply,Subgroup.coe_mul,
    hh,mul_one]
  rw [mul_assoc _ (p j),← he,← mul_assoc _ t v,← mul_assoc, mul_inv_cancel_right,mul_assoc]

theorem signed_cover {U : Subgroup (Single F n)} {a b : ListAt F n (d+1)}
    (h : Tracks U a b) :
    ∃ v, Cover U (signedSheet a 1) (signedSheet b v) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v⁻¹,fun i => ?_⟩
  obtain ⟨t,ht,hc⟩ := hv i
  exact signed_across ht hc

#print axioms signed_row
#print axioms read_signed
#print axioms signed_across
#print axioms signed_cover

end WeightProof.Horn

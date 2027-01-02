import HornClear

/-!
Restore exact equality of a finite family of faces without reintroducing a discrepancy.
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

def side (F : Type) [Field F] (i : Fin (d+2)) :
    Disc F (d+1) →* Disc F d := select F i.succAbove

theorem side_letter (i : Fin (d+2)) (a : Disc F (d+1)) :
    erase F i (letter a) = letter (side F i a) := transport_letter _ _

theorem side_onto (i : Fin (d+2)) : Function.Surjective (side F i) := by
  intro a
  obtain ⟨_,u,rfl⟩ := row_exists a
  obtain ⟨v,hv⟩ := Function.Injective.hasLeftInverse (Fin.succAbove_right_injective (p := i))
  refine ⟨row (u ∘ v),?_⟩
  rw [side,select_row,Function.comp_assoc,show v ∘ i.succAbove = id from funext hv,Function.comp_id]

theorem make_exact (S : Finset I) (f : I → M →* N) (hs : ∀ i, Function.Surjective (f i))
    {x : Words M} (h : ∀ i ∈ S, transport (f i) x = 0) :
    ∃ (k : ℕ) (a b : M), 0 < k ∧ (k:ℚ) • x = letter a - letter b ∧
      ∀ i ∈ S, f i a = f i b := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨k,a,b,hk,he⟩ := two x
    exact ⟨k,a,b,hk,he,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨k,a,b,hk,he,hh⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hj := congrArg (transport (f i)) he
    rw [map_smul,h i (Finset.mem_insert_self ..),smul_zero,map_sub,transport_letter,
      transport_letter,eq_comm,sub_eq_zero] at hj
    obtain ⟨l,c,hl,hc⟩ := clear_letter hj
    obtain ⟨u,rfl⟩ := hs i c
    refine ⟨l*k,u*a^l,u*b^l,Nat.mul_pos hl hk,?_,?_⟩
    · rw [Nat.cast_mul,mul_smul,he,smul_sub,letter_mul,letter_mul,letter_pow,letter_pow]
      abel
    intro j hmem
    rw [map_mul,map_mul,map_pow,map_pow]
    rcases Finset.mem_insert.mp hmem with rfl|ht
    · exact hc
    rw [hh j ht]

theorem exact_faces (r : ℕ) {x : Chains F (d+1)} (h : Ready r x) :
    ∃ (k : ℕ) (a b : Disc F (d+1)), 0 < k ∧ (k:ℚ) • x = letter a - letter b ∧
      ∀ j : Fin (d+2), j.val < r → side F j a = side F j b := by
  let S := Finset.univ.filter (fun j : Fin (d+2) => j.val < r)
  obtain ⟨k,a,b,hk,he,hh⟩ := make_exact S (side F) side_onto (x := x)
    (fun j hj => h j (Finset.mem_filter.mp hj).2)
  exact ⟨k,a,b,hk,he,fun j hj => hh j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

#print axioms side_letter
#print axioms side_onto
#print axioms make_exact
#print axioms exact_faces

end WeightProof.Horn

import HornLast

/-!
Cancel every side by the regular action of a finite group, keeping the full multiplicity at the end.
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

def tops [Fintype G] (a : ListAt F n (d+1)) (f : G → Single F n) : Disc F (d+2) :=
  ∏ t : G, row (top a (f t))

omit [Group G] in
theorem tops_end [Fintype G] (a : ListAt F n (d+1)) (f : G → Single F n) :
    endFace F (d+1) (tops a f) = row a ^ Fintype.card G := by
  simp only [tops,map_prod,top_end,Finset.prod_const,Finset.card_univ]

theorem finite_cone [Fintype G] {a b : ListAt F n (d+1)} (f : G →* Single F n)
    (v : Single F n) (h : ∀ i, ∃ t, Carries a b i (f t * v)) :
    Along (tops a f) (tops b (fun t => f t * v)) := by
  intro i hi
  let j : Fin (d+2) := ⟨i.val,hi⟩
  obtain ⟨t,ht⟩ := h j
  rw [tops,tops,map_prod,map_prod,show i = j.castSucc from Fin.ext rfl]
  refine Fintype.prod_equiv (Equiv.mulRight t) _ _ fun k => ?_
  rw [Equiv.coe_mulRight,map_mul,mul_assoc]
  exact top_match ht _

theorem finite_extends {a b : ListAt F n (d+1)} (h : FiniteMoves a b) :
    Extends (row a) (row b) := by
  obtain ⟨G,gg,fg,f,v,h⟩ := h
  exact ⟨Fintype.card G,1,_,_,Fintype.card_pos,finite_cone f v h,
    (tops_end a f).trans (one_mul _).symm,(tops_end b _).trans (one_mul _).symm⟩

def Possible (a b : Disc F (d+1)) : Prop :=
  ∃ (k : ℕ) (u : Disc F (d+1)) (n : ℕ) (x y : ListAt F n (d+1)), 0 < k ∧
    row x = u * a^k ∧ row y = u * b^k ∧ FiniteMoves x y

theorem possible_extends {a b : Disc F (d+1)} (h : Possible a b) : Extends a b := by
  obtain ⟨k,u,n,x,y,hk,hx,hy,h⟩ := h
  obtain ⟨l,v,s,t,hl,hr,he,hf⟩ := finite_extends h
  rw [hx,mul_pow,← pow_mul,← mul_assoc] at he
  rw [hy,mul_pow,← pow_mul,← mul_assoc] at hf
  exact ⟨k*l,v*u^l,s,t,Nat.mul_pos hk hl,hr,he,hf⟩

#print axioms tops_end
#print axioms finite_cone
#print axioms finite_extends
#print axioms possible_extends

end WeightProof.Horn

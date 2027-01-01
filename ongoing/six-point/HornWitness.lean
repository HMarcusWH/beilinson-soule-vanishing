import HornFaces

/-!
A normalized boundary is a single pair with all but the last face matched.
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

def Matched (a b : Disc F (d+1)) : Prop := ∀ j, side F j a = side F j b

def Along (a b : Disc F (d+1)) : Prop :=
  ∀ j : Fin (d+2), j.val < d+1 → side F j a = side F j b

def endFace (F : Type) [Field F] (d : ℕ) : Disc F (d+1) →* Disc F d :=
  side F (Fin.last (d+1))

def Extends (a b : Disc F (d+1)) : Prop :=
  ∃ (k : ℕ) (u : Disc F (d+1)) (s t : Disc F (d+2)), 0 < k ∧ Along s t ∧
    endFace F (d+1) s = u*a^k ∧ endFace F (d+1) t = u*b^k

theorem matched_pure {a b : Disc F (d+1)} (h : Matched a b) :
    Pure (letter a - letter b) := by
  intro j
  rw [map_sub,side_letter,side_letter,h j,sub_self]

theorem matched_cycle {a b : Disc F (d+1)} (h : Matched a b) :
    (output F (d+1)).mkQ (letter a - letter b) ∈ homology F d :=
  down_pure (matched_pure h)

theorem matched_class (x : homology F d) :
    ∃ (k : ℕ) (a b : Disc F (d+1)), 0 < k ∧ Matched a b ∧
      (output F (d+1)).mkQ (letter a - letter b) = (k:ℚ) • x.val := by
  obtain ⟨z,hz,hp⟩ := normal x
  obtain ⟨k,a,b,hk,he,hr⟩ := exact_faces (d+2) (x := z) (fun j _ => hp j)
  exact ⟨k,a,b,hk,(fun j => hr j j.isLt),by rw [← he,map_smul,hz]⟩

theorem along_boundary {s t : Disc F (d+1)} (h : Along s t) :
    (output F d).mkQ (letter (endFace F d s) - letter (endFace F d t)) = 0 := by
  have hr : Ready (d+1) (letter s - letter t) := by
    intro i hi
    rw [map_sub,side_letter,side_letter,h i hi,sub_self]
  have he := (zero_class (down F d (letter s - letter t))).mpr ⟨_,rfl⟩
  rw [ready_end hr,map_sub,side_letter,side_letter,map_smul,smul_eq_zero] at he
  exact he.resolve_left (by exact pow_ne_zero _ (by norm_num))

theorem extends_zero {a b : Disc F (d+1)} (h : Extends a b) :
    (output F (d+1)).mkQ (letter a - letter b) = 0 := by
  obtain ⟨k,u,s,t,hk,hr,he,hf⟩ := h
  have hh := along_boundary hr
  rw [he,hf,letter_mul,letter_mul,letter_pow,letter_pow,add_sub_add_left_eq_sub,
    ← smul_sub,map_smul,smul_eq_zero] at hh
  exact hh.resolve_left (by exact_mod_cast hk.ne')

#print axioms matched_pure
#print axioms matched_cycle
#print axioms matched_class
#print axioms along_boundary
#print axioms extends_zero

end WeightProof.Horn

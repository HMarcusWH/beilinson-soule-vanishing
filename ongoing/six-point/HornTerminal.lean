import HornWitness

/-!
The common summand in the two prescribed end faces can be made identical.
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

theorem match_end {a b : Disc F (d+1)} {s t : Disc F (d+2)} (h : Along s t)
    {k : ℕ} (hk : 0 < k)
    (he : letter (endFace F (d+1) s) - letter (endFace F (d+1) t) =
      (k:ℚ) • (letter a - letter b)) :
    Extends a b := by
  let v := endFace F (d+1)
  have he' : letter (v s * b^k) = letter (v t * a^k) := by
    rw [letter_mul,letter_mul,letter_pow,letter_pow]
    rw [smul_sub] at he
    rw [add_comm (letter (v t))]
    exact sub_eq_sub_iff_add_eq_add.mp he
  obtain ⟨l,u,hl,hu⟩ := clear_letter he'
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul] at hu
  obtain ⟨z,hz⟩ := side_onto (Fin.last (d+2)) (u*a^(k*l)*b^(k*l))
  change v z = _ at hz
  refine ⟨k*l,u*(v s^l*b^(k*l)),z*s^l,z*t^l,Nat.mul_pos hk hl,?_,?_,?_⟩
  · intro j hj
    rw [map_mul,map_mul,map_pow,map_pow,h j hj]
  · change v (z*s^l) = _
    rw [map_mul,map_pow,hz]
    ac_rfl
  · change v (z*t^l) = _
    rw [map_mul,map_pow,hz,hu]
    ac_rfl

theorem zero_extends {a b : Disc F (d+1)} (hp : Pure (letter a - letter b))
    (h : (output F (d+1)).mkQ (letter a - letter b) = 0) : Extends a b := by
  obtain ⟨y,hr,hy⟩ := normal_fill hp h
  let c := (-1:ℚ)^(d+2)
  have hy' : erase F (Fin.last (d+2)) (c • y) = letter a - letter b := by
    rw [map_smul]
    exact (ready_end hr).symm.trans hy
  have hr' : Ready (d+2) (c • y) := fun j hj => by rw [map_smul,hr j hj,smul_zero]
  obtain ⟨k,s,t,hk,he,ha⟩ := exact_faces _ hr'
  apply match_end ha hk
  rw [← hy',← map_smul,he,map_sub,side_letter,side_letter]
  rfl

theorem extends_iff {a b : Disc F (d+1)} (h : Matched a b) :
    Extends a b ↔ (output F (d+1)).mkQ (letter a - letter b) = 0 :=
  ⟨extends_zero,zero_extends (matched_pure h)⟩

#print axioms match_end
#print axioms zero_extends
#print axioms extends_iff

end WeightProof.Horn

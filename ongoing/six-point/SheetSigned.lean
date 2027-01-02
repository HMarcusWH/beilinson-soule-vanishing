import SheetOrigin

/-!
Signed bases provide regular sheet labels. The class thus lifts to primitive homology of every tracking subgroup.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Copies

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases




open WeightProof.ConfigK

open WeightProof.Horn
variable {S : Type} [Group S] [Fintype S]


variable {U : Subgroup (Single F n)} {a b : ListAt F n (d+1)}

theorem sign_one {v t : Single F n} {i : Fin (d+2)} (h : Horn.Carries a b i (t*v)) :
    ∃ c : Labels F n (d+1), ∀ s j,
      signedSheet b v⁻¹ (s * c) (i.succAbove j) =
        signedSheet a 1 s (i.succAbove j) * t := by
  choose p hp he using h
  let c : Labels F n (d+1) :=
    i.insertNth (α := fun _ => signs F n) 1 (fun j => ⟨p j,hp j⟩)
  refine ⟨c,fun s j => ?_⟩
  have hh : (c (i.succAbove j)).val = p j := by simp [c]
  simp only [signedSheet,Pi.mul_apply,Subgroup.coe_mul,hh,mul_one]
  rw [mul_assoc _ (p j),← he,← mul_assoc _ t v,← mul_assoc, mul_inv_cancel_right,mul_assoc]

theorem tracks_primitive (h : Tracks U a b) :
    ∃ z : Slat.Cycle U (d+1), cl _ z ∈ Prim U (d+1) ∧
      z.val.support.card ≤ 2 * volume F n (d+1) ∧
      (volume F n (d+1) : ℚ) • (output F (d+1)).mkQ (letter (row a) - letter (row b)) =
        (comparison F d (symbol U.subtype (cl _ z))).val := by
  obtain ⟨v,hv⟩ := h
  choose t ht hc using hv
  choose c he using fun i => sign_one (hc i)
  have hw : Match c t (signedSheet a 1) (signedSheet b v⁻¹) := he
  obtain ⟨z,hz,hb,hr⟩ := primitive_origin hw ht (MonoidHom.id _)
  rw [read_signed,read_signed,← smul_sub,map_smul,MonoidHom.id_comp] at hr
  exact ⟨z,hz,hb,hr⟩

theorem primitive_survivor [Infinite F] (h : Tracks U a b) (hf : Fails q ⟨n,a,b⟩) :
    ∃ x : Prim U (d+1), detect q U.subtype x.val ≠ 0 := by
  obtain ⟨z,hz,_,he⟩ := tracks_primitive h
  refine ⟨⟨_,hz⟩,fun ha => ?_⟩
  have hi := (pick_iff (absolute_band (by omega) _)).mp ha
  have eq := subdivide U (cl _ z) he q
  change isolate _ q (d+1) (symbol U.subtype (cl _ z)) = 0 at hi
  rw [hi,map_zero,ZeroMemClass.coe_zero,smul_zero,smul_eq_zero] at eq
  have hk : (volume F n (d+1) : ℚ) ≠ 0 := by exact_mod_cast (volume_pos F n (d+1)).ne'
  apply hf
  apply extends_possible
  exact zero_extends (sieve_pure (u := ⟨n,a,b⟩)
    (matched_pure (paired_matched (tracks_paired h))) _ _) (eq.resolve_left hk)

#print axioms sign_one
#print axioms tracks_primitive
#print axioms primitive_survivor

end WeightProof.Copies

import CofactorTransversal

/-!
Lift words using the chosen common colours and recover the full subgroup.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Cofactor

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


variable {U : Fin d → Subgroup G} {L : Subgroup G} {e : Fin (m+1) ↪ Fin d}

theorem lift_word (ht : Across U e L) (x : G) (hx : x ∈ Subgroup.closure (moves U)) :
    ∃ (r : G) (y : L), (∀ j, r ∈ U (e j)) ∧
        y ∈ Subgroup.closure (moves (restrictFamily U e L)) ∧ r * y.val = x := by
  let W := Subgroup.closure (moves (restrictFamily U e L))
  have hs (g : G) (hg : g ∈ moves U) (x : G)
      (h : ∃ (r : G) (y : L), (∀ j, r ∈ U (e j)) ∧ y ∈ W ∧ r * y.val = x) :
      ∃ (r : G) (y : L), (∀ j, r ∈ U (e j)) ∧ y ∈ W ∧ r * y.val = g*x := by
    obtain ⟨r,y,hr,hy,rfl⟩ := h
    obtain ⟨s,z,hw,hz,he⟩ := step ht hg hr
    refine ⟨s,z*y,hw,W.mul_mem (Subgroup.subset_closure hz) hy,?_⟩
    rw [Subgroup.coe_mul,← mul_assoc,he,mul_assoc]
  induction hx using Subgroup.closure_induction_left with
  | one => exact ⟨1,1,fun _ => Subgroup.one_mem _,W.one_mem,one_mul _⟩
  | mul_left g hg x _ ih => exact hs g hg x ih
  | inv_mul_cancel g hg x _ ih => exact hs g⁻¹ (inv_move hg) x ih

theorem faces_across (hu : ∀ i, Finite (U i)) (hc : Subgroup.closure (moves U) = ⊤)
    (ht : Across U e L) : Faces L (m+1) := by
  let W := Subgroup.closure (moves (restrictFamily U e L))
  refine ⟨restrictFamily U e L,fun i => finite_pull L.subtype_injective (U (e i)),top_unique ?_⟩
  intro z _
  obtain ⟨r,x,hr,hx,he⟩ := lift_word ht z.val (by rw [hc]; trivial)
  have he' : (z * x⁻¹).val = r := by rw [Subgroup.coe_mul,Subgroup.coe_inv,← he,mul_inv_cancel_right]
  have hy : z * x⁻¹ ∈ moves (restrictFamily U e L) :=
    ⟨0,fun j _ => (show (z * x⁻¹).val ∈ U (e j) from he'.symm ▸ hr j)⟩
  have hh := W.mul_mem (Subgroup.subset_closure hy) hx
  rwa [inv_mul_cancel_right] at hh

#print axioms lift_word
#print axioms faces_across

end WeightProof.Cofactor

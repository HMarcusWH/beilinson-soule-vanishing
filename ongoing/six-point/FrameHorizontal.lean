import FrameRows
import FrameMean

/-!
Use the head of a bar generator to transport the generic evaluation.
This gives a natural primitive in the direction of deleting marks.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


variable {B : Design G V} {h g : Row G V} {L : List V}

def insertMark (B : Design G V) (μ : (V → ℚ) →ₗ[ℚ] ℚ) (h : Row G V) : Row G V :=
  fun K => Finsupp.linearCombination ℚ fun s =>
    transported B μ s.head (fun a => h (a::K) (one s))

theorem insert_one (B : Design G V) (μ : (V → ℚ) →ₗ[ℚ] ℚ)
    (h : Row G V) (K : List V) (s : Slat G) :
    insertMark B μ h K (one s) = transported B μ s.head (fun a => h (a::K) (one s)) := by
  rw [insertMark,one,Finsupp.linearCombination_single,one_smul]
  rfl

theorem natural_insert (μ : (V → ℚ) →ₗ[ℚ] ℚ) (hn : Natural B h) :
    Natural B (insertMark B μ h) := by
  intro a K x
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hh (v : V) := hn a (B.act s.head v::K) (one s)
  rw [shift,send_one,insert_one,insert_one,head_map]
  congr 1
  change μ _ = μ _
  congr 1
  funext v
  rw [B.mult]
  have he := hh v
  rw [shift,send_one] at he
  exact he

theorem eval_coeff (F : List V → V → ℚ) (K : List V) (a : V) :
    faces F K a = faces (fun J => F J a) K := by
  induction K generalizing F with
  | nil => rfl
  | cons b K ih => rw [faces,Pi.sub_apply,faces,ih]

theorem faces_insert {μ : (V → ℚ) →ₗ[ℚ] ℚ} (hm : Evaluates B d μ) (hp : p ≤ d)
    (hh : Flat B p h) (hl : Full B p L) : faces (insertMark B μ h) L = h L := by
  apply LinearMap.ext
  intro x
  rw [expand x,map_sum,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul,map_smul,faces_at]
  congr 1
  let F : List V → V → ℚ := fun K a => h (a::K) (one s)
  let mu := transported B μ s.head
  have he : faces (fun K => insertMark B μ h K (one s)) L = mu (faces F L) := by
    refine Eq.trans ?_ (faces_map mu.toAddMonoidHom F L).symm
    exact faces_congr fun K _ _ => insert_one B μ h K s
  rw [he]
  refine transported_eval hm s.head L hl.1 (hl.2.le.trans hp) _ _ ?_
  intro a ha
  have ht := hh (a::L) ⟨ha,by simp [hl.2]⟩
  rw [faces,sub_eq_zero] at ht
  rw [eval_coeff,ht,faces_at]

#print axioms insert_one
#print axioms natural_insert
#print axioms eval_coeff
#print axioms faces_insert

end WeightProof.Frame

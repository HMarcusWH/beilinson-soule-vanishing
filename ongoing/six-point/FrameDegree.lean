import FrameRows

/-!
Truncate a form only when the recursion returns. This turns the
horizontal identity in the required degree into an unrestricted one.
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

def portion (q : ℕ) : Chain G →ₗ[ℚ] Chain G :=
  Finsupp.linearCombination ℚ (fun s => if s.len = q then one s else 0)

omit [Group G] in
theorem portion_one (q : ℕ) (s : Slat G) :
    portion q (one s) = if s.len = q then one s else 0 := by
  rw [portion,one,Finsupp.linearCombination_single,one_smul]
  rfl

omit [Group G] in
theorem portion_mem (q : ℕ) (x : Chain G) : portion q x ∈ Degree G q := by
  rw [expand x,map_sum]
  refine (Degree G q).sum_mem fun s _ => ?_
  rw [map_smul,portion_one]
  refine (Degree G q).smul_mem _ ?_
  split
  · exact Finsupp.single_mem_supported _ _ ‹s.len = q›
  exact (Degree G q).zero_mem

omit [Group G] in
theorem portion_eq {x : Chain G} (hx : x ∈ Degree G q) : portion q x = x := by
  rw [expand x,map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h : s.len = q := (Finsupp.mem_supported _ _).mp hx hs
  rw [map_smul,portion_one,ite_eq_left h]

theorem portion_shift (q : ℕ) (a : G) (x : Chain G) :
    portion q (shift a x) = shift a (portion q x) := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [shift,send_one,portion_one,portion_one,len_map]
  split <;> simp only [send_one,map_zero]

theorem erase_at (hn : Natural B g) (hi : Integrates B p (q+1) h g)
    (hf : ∀ L, Full B (p+1) L → ∀ x ∈ Degree G q, faces g L x = 0) :
    Erases B p (q+1) h := by
  refine ⟨fun K => (g K).comp (portion q),?_,?_,?_⟩
  · intro a K x
    rw [LinearMap.comp_apply,portion_shift,hn a K _,LinearMap.comp_apply]
  · intro K hK
    apply LinearMap.ext
    intro x
    rw [faces_at]
    change faces (fun J => g J (portion q x)) K = 0
    rw [← faces_at]
    exact hf _ hK _ (portion_mem q x)
  intro K hK x hx
  have hh : raw x ∈ Degree G q := raw_degree hx
  rw [LinearMap.comp_apply,portion_eq hh]
  exact hi _ hK _ hx

#print axioms portion_one
#print axioms portion_mem
#print axioms portion_eq
#print axioms portion_shift
#print axioms erase_at

end WeightProof.Frame

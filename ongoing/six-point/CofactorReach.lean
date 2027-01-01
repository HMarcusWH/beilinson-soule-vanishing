import CofactorSchreier

/-!
Removing one colour strictly enlarges the reachable set of cosets, unless every coset has been reached.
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


variable {U : Fin d → Subgroup G} {L : Subgroup G} {T : Finset (Fin d)}

def common (U : Fin d → Subgroup G) (T : Finset (Fin d)) : Subgroup G where
  carrier := {g | ∀ i, i ∉ T → g ∈ U i}
  one_mem' := fun _ _ => Subgroup.one_mem _
  mul_mem' := fun hx hy i hi => (U i).mul_mem (hx i hi) (hy i hi)
  inv_mem' := fun hx i hi => (U i).inv_mem (hx i hi)

def reach (U : Fin d → Subgroup G) (L : Subgroup G) (T : Finset (Fin d)) :
    Set (G ⧸ L) := {q | ∃ x ∈ common U T, QuotientGroup.mk x = q}

theorem wider (i : Fin d) : common U T ≤ common U (insert i T) :=
  fun _ hx j hj => hx j (fun h => hj (Finset.mem_insert_of_mem h))

theorem grow (h : Subgroup.closure (moves U) = ⊤)
    (ht : reach U L T ≠ Set.univ) :
    ∃ i, reach U L T ⊂ reach U L (insert i T) := by
  by_contra he
  have hs (g : G) (hg : g ∈ moves U) (x : G) (hx : QuotientGroup.mk x ∈ reach U L T) :
      QuotientGroup.mk (g*x) ∈ reach U L T := by
    obtain ⟨i,hi⟩ := hg
    obtain ⟨r,hr,heq⟩ := hx
    have hu : g ∈ common U (insert i T) :=
      fun j hj => hi j (fun e => hj (e.symm ▸ Finset.mem_insert_self i T))
    have hh : QuotientGroup.mk (g*x) ∈ reach U L (insert i T) := by
      refine ⟨g*r,Subgroup.mul_mem _ hu (wider i hr),QuotientGroup.eq.mpr ?_⟩
      rw [_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left]
      exact QuotientGroup.eq.mp heq
    by_contra hn
    refine he ⟨i,?_,fun h => hn (h hh)⟩
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,wider i hz,rfl⟩
  apply ht
  apply Set.eq_univ_of_forall
  intro q
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
  have hx : x ∈ Subgroup.closure (moves U) := by rw [h]; trivial
  induction hx using Subgroup.closure_induction_left with
  | one => exact ⟨1,Subgroup.one_mem _,rfl⟩
  | mul_left g hg x _ ih => exact hs g hg _ ih
  | inv_mul_cancel g hg x _ ih => exact hs _ (inv_move hg) _ ih

#print axioms wider
#print axioms grow

end WeightProof.Cofactor

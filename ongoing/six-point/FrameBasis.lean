import FrameVectors

/-!
All independent lists of a fixed length form one orbit.
Extend the linear equivalence of their spans before passing to matrices.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open Matrix Module WeightProof.Polar

variable {F : Type} [Field F] {m : ℕ}

variable {L K : List (Vec F n)}

theorem rows_unit (f : Vec F n ≃ₗ[F] Vec F n) :
    ∃ g : Single F n, ∀ x, rowAct g x = f x := by
  let A := LinearMap.toMatrix' f.toLinearMap
  let B := LinearMap.toMatrix' f.symm.toLinearMap
  have ha : f.symm.toLinearMap.comp f.toLinearMap = LinearMap.id :=
    LinearMap.ext (fun x => f.symm_apply_apply x)
  have hb : f.toLinearMap.comp f.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext (fun x => f.apply_symm_apply x)
  have h₁ : Aᵀ * Bᵀ = 1 := by
    rw [← transpose_mul,show B*A = 1 by
      unfold A B
      rw [← LinearMap.toMatrix'_comp,ha,LinearMap.toMatrix'_id],transpose_one]
  have h₂ : Bᵀ * Aᵀ = 1 := by
    rw [← transpose_mul,show A*B = 1 by
      unfold A B
      rw [← LinearMap.toMatrix'_comp,hb,LinearMap.toMatrix'_id],transpose_one]
  refine ⟨⟨Aᵀ,Bᵀ,h₁,h₂⟩,fun x => ?_⟩
  change x ᵥ* Aᵀ = f x
  rw [vecMul_transpose]
  exact LinearMap.toMatrix'_mulVec _ _

theorem row_transport {f g : Fin m → Vec F n} (hf : LinearIndependent F f)
    (hg : LinearIndependent F g) : ∃ a : Single F n, ∀ i, rowAct a (f i) = g i := by
  let E := hf.linearCombinationEquiv.symm.trans hg.linearCombinationEquiv
  obtain ⟨u,hu⟩ := Submodule.exists_linearEquiv_restrict_eq E
  obtain ⟨a,ha⟩ := rows_unit u
  refine ⟨a,fun i => ?_⟩
  have hh := hu (hf.linearCombinationEquiv (Finsupp.single i 1))
  rw [ha]
  simp [E] at hh
  exact hh.symm

theorem row_base (hl : Full (vectors F n) p L) : Base (vectors F n) p L := by
  refine ⟨hl,fun K hK => ?_⟩
  have he := hl.2.trans hK.2.symm
  have hk := ((indep_iff K).mp hK.1).comp (Fin.cast he) (Fin.cast_injective he)
  obtain ⟨a,ha⟩ := row_transport ((indep_iff L).mp hl.1) hk
  refine ⟨a,?_⟩
  change L.map (rowAct a) = K
  refine List.ext_get (List.length_map _ |>.trans he) ?_
  intro i hi _
  rw [List.get_eq_getElem,List.getElem_map,List.get_eq_getElem]
  exact ha ⟨i,by simpa using hi⟩

#print axioms rows_unit
#print axioms row_transport
#print axioms row_base

end WeightProof.Frame

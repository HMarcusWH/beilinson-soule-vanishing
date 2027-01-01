import PlaneBase
import PaintTest

/-!
Generic vector choices project to admissible projective choices without increasing the set of translating group elements.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Plane

open WeightProof.Frame WeightProof.Rays WeightProof.Polar WeightProof.Integral Matrix

variable {F : Type} [Field F] {v w : Vec F 3} {d q : ℕ}

variable {A C X Y Z : Mark F} {L J : List (Mark F)} {g t : Single F 3}

variable {K I : List (Vec F 3)} {S : Finset (Single F 3)}

theorem mark_single (h : IndependentRows [v]) : Point (lineOf v) := by
  refine ⟨v,?_,rfl⟩
  exact ((indep_iff _).mp h).ne_zero ⟨0,by simp⟩

theorem mark_pair (h : IndependentRows [v,w]) : lineOf v ≠ lineOf w := by
  intro he
  obtain ⟨a,ha⟩ := line_factor he
  have hh := linearIndependent_fin2.mp
    (show LinearIndependent F (fun i : Fin 2 => [v,w].get i) from (indep_iff _).mp h)
  exact hh.2 a ha

theorem projected_good (h : General K) : Admissible (K.map lineOf) := by
  induction K with
  | nil => exact ⟨List.nodup_nil,by simp⟩
  | cons a K ih =>
    have ht := ih (fun I hi => h I (hi.cons a))
    rw [List.map_cons]
    refine ⟨List.nodup_cons.mpr ⟨?_,ht.1⟩,
      List.forall_mem_cons.mpr ⟨mark_single (h _ (List.Sublist.cons_cons a
        (List.nil_sublist K)) (by simp)),ht.2⟩⟩
    intro he
    obtain ⟨v,hv,he⟩ := List.mem_map.mp he
    exact mark_pair (h [a,v] ((List.singleton_sublist.mpr hv).cons_cons _) (by simp)) he.symm

theorem projected_pool (hl : L ∈ pool (space F) S (K.map lineOf)) :
    ∃ I ∈ pool (arbitraryRows F 3) S K, L = I.map lineOf := by
  induction K generalizing L with
  | nil =>
    simp [pool] at hl
    exact ⟨[],by simp [pool],hl⟩
  | cons a K ih =>
    obtain ⟨u,hu,hh⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨J,hj,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨I,hi,rfl⟩ := ih hj
    refine ⟨_,pool_cons (a := a) hu hi,?_⟩
    change turn u (lineOf a) :: I.map lineOf = (rowAct u a :: I).map lineOf
    rw [turn_line,List.map_cons]

theorem projected_ready (h : Ready (arbitraryRows F 3) S K) :
    Ready (space F) S (K.map lineOf) := by
  induction K with
  | nil => trivial
  | cons a K ih =>
    refine ⟨ih h.1,fun L hl => ?_⟩
    obtain ⟨I,hi,rfl⟩ := projected_pool (K := a::K) hl
    exact projected_good (ready_good h hi)

#print axioms mark_single
#print axioms mark_pair
#print axioms projected_good
#print axioms projected_pool
#print axioms projected_ready

end WeightProof.Plane

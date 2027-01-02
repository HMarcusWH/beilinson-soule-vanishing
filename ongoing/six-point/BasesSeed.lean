import BasesPrismEval
import PolarProject

/-!
A representative for an arbitrary rational functional on group homology.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Bases

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


theorem lifts_form (l : Hom G d →ₗ[ℚ] ℚ) :
    ∃ f : Frame.Form G, ∀ x : Slat.Cycle G d, f x.val = l (cl d x) := by
  let S : Set (Chain G × ℚ) := {u | ∃ x : Slat.Cycle G d, x.val = u.1 ∧ l (cl d x) = u.2}
  have hz : (0 : Chain G × ℚ) ∈ S := ⟨0,rfl,by rw [map_zero,map_zero];rfl⟩
  have hadd : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S := by
    rintro u ⟨x,he,hf⟩ v ⟨y,hu,hv⟩
    exact ⟨x+y,by rw [Submodule.coe_add,he,hu];rfl,by rw [map_add,map_add,hf,hv];rfl⟩
  have graph : ∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u.2 = v.2 := by
    rintro u ⟨x,he,hf⟩ v ⟨y,hu,hv⟩ heq
    have hh : x = y := Subtype.ext (he.trans (heq.trans hu.symm))
    rw [← hf,← hv,hh]
  obtain ⟨g,hg⟩ := graph_extension S ⟨0,hz⟩ hadd graph
  exact ⟨g,fun x => hg (_,_) ⟨x,rfl,rfl⟩⟩

def probe (d : ℕ) (g : Frame.Form G) (K : List G) : ℚ :=
  if K.length = d+1 then g (Slat.N (atom K)) else 0

theorem probe_move (d : ℕ) (g : Frame.Form G) (a : G) (K : List G) :
    probe d g (K.map (· * a)) = probe d g K := by
  rw [probe,probe,List.length_map,atom_map,N_send]

theorem probe_chain (g : Frame.Form G) (x : Chain G) (h : x ∈ Degree G d) :
    lin (probe d g) x = g (Slat.N x) := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have he : s.len = d := (Finsupp.mem_supported _ _).mp h hs
  rw [lin_one,probe,points_size,he,ite_eq_left rfl,atom_points]

theorem genuine (l : Hom G d →ₗ[ℚ] ℚ) :
    ∃ f : List G → ℚ, (∀ a K, f (K.map (· * a)) = f K) ∧ Strict f (d+1) ∧
      faces f = 0 ∧ ∀ x : Slat.Cycle G d, lin f x.val = l (cl d x) := by
  obtain ⟨g,hg⟩ := lifts_form l
  have hs : Strict (probe d g) (d+1) := fun _ h => ite_eq_right h
  refine ⟨probe d g,probe_move _ _,hs,?_,fun x => ?_⟩
  · ext K
    by_cases hk : K.length = d+2
    · have he : faces (probe d g) K = g (bd (atom K)) := by
        rw [bd_eq,atom_raw]
        refine Eq.trans ?_ (faces_map (g.comp Slat.N).toAddMonoidHom atom K).symm
        exact faces_congr fun J _ hj => by rw [probe,ite_eq_left (by omega)];rfl
      have hb : bd (atom K) ∈ Boundary G d :=
        ⟨_,N_graded (atom_degree hk),bd_N _⟩
      let x : Slat.Cycle G d := ⟨_,boundary_le hb⟩
      rw [he,hg x,(cl_zero d x).mpr hb,map_zero]
      rfl
    exact faces_zero fun J _ hj => hs J (by omega)
  rw [probe_chain g _ (graded_le x.property.1),N_eq x.property.1,hg]

#print axioms lifts_form
#print axioms probe_move
#print axioms probe_chain
#print axioms genuine

end WeightProof.Bases

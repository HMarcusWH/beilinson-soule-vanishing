import BasesTail

/-!
Assembling cochains of arbitrary ranks by a single extension of eventual evaluation.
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


variable {v : EndMap F p} {e : EndValue} {z : List (Disc F d)}

theorem assemble_exists (d : ℕ) (e : EndValue) (hv : NaturalEnd v) :
    ∃ b : Maps (Disc F d), Strict b p ∧ ∀ (n : ℕ) (K : List (Equipment F n p)),
      K.length = d+1 → b (display d (bundle F n p) K) = e.atEnd (glimpse v K) := by
  have aux (z : List (Disc F d)) : ∃ c : ℚ, (z.length ≠ p → c = 0) ∧
      ∀ (n : ℕ) (K : List (Equipment F n p)), K.length = d+1 →
        display d (bundle F n p) K = z → c = e.atEnd (glimpse v K) := by
    by_cases h : z.length = p
    · obtain ⟨m,hm⟩ := present z h
      obtain ⟨L,hl,he⟩ := hm m le_rfl
      refine ⟨e.atEnd (glimpse v L),fun hn => (hn h).elim,fun n K hk hx => ?_⟩
      exact glimpse_same v hv e hl hk (he.trans hx.symm)
    refine ⟨0,fun _ => rfl,fun _ _ _ he => ?_⟩
    exact (h (by rw [← he,display,List.length_map,bundle_len])).elim
  choose b hb hb' using aux
  exact ⟨b,hb,fun n K hk => hb' _ _ _ hk rfl⟩

theorem glimpse_face (v : EndMap F p) (K : List (Equipment F n p))
    (h : n ≤ m) :
    faces (fun L => glimpse v L m) K =
      mix (gears F m p) (faces (v m)) (K.map (raiseGear F p h)) := by
  rw [mix_faces,faces_list]
  exact faces_congr fun _ _ _ => by rw [glimpse,dite_eq_left h]

theorem assemble_face {b : Maps (Disc F d)} (e : EndValue) (v : EndMap F p)
    (hb : ∀ n (K : List (Equipment F n p)), K.length = d+1 →
      b (display d (bundle F n p) K) = e.atEnd (glimpse v K))
    (K : List (Equipment F n p)) (hk : K.length = d+2) :
    up F d b (display (d+1) (bundle F n p) K) = e.atEnd (faces (glimpse v) K) := by
  have he := congrFun (value_step (bundle F n p) b) K
  rw [value,ite_eq_left hk] at he
  rw [he]
  refine Eq.trans ?_ (faces_map e.atEnd.toAddMonoidHom (glimpse v) K).symm
  refine faces_congr fun J _ hj => ?_
  have hJ : J.length = d+1 := by omega
  rw [value,ite_eq_left hJ]
  exact hb _ _ hJ

theorem face_app (v : EndMap F p) (K : List (Equipment F n p)) (m : ℕ) :
    faces (glimpse v) K m = faces (fun L => glimpse v L m) K :=
  faces_map (Pi.evalAddMonoidHom _ m) (glimpse v) K

#print axioms assemble_exists
#print axioms glimpse_face
#print axioms assemble_face
#print axioms face_app

end WeightProof.Bases

import BasesAssemble

/-!
A primitive can be chosen on the stable quotient if one exists at every finite stage.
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

def Integrals (v : EndMap F p) (u : Maps (Disc F (d+1))) :=
  ∀ n (K : List (Equipment F n p)), K.length = d+2 →
    faces (v n) K = u (display (d+1) (bundle F n p) K)

theorem assemble_up {b : Maps (Disc F d)} {u : Maps (Disc F (d+1))}
    (e : EndValue) (v : EndMap F p) (hu : Strict u p) (he : Integrals v u)
    (hs : Strict b p) (hb : ∀ n (K : List (Equipment F n p)), K.length = d+1 →
      b (display d (bundle F n p) K) = e.atEnd (glimpse v K)) :
    up F d b = u := by
  ext L
  by_cases hl : L.length = p
  · obtain ⟨n,hn⟩ := present L hl
    obtain ⟨K,hk,rfl⟩ := hn n le_rfl
    rw [assemble_face e v hb K hk]
    apply e.same _ _ n
    intro m hm
    rw [face_app,glimpse_face v K hm,gear_fixed (d := d+1) (by simpa using hk) u _ (he m),
      display_raised]
  rw [hu L hl,up_apply]
  exact Finset.sum_eq_zero fun _ _ => by rw [hs _ (by simpa using hl),mul_zero]

theorem assemble_exact {u : Maps (Disc F (d+1))} (hu : Strict u p)
    (hv : NaturalEnd v) (he : Integrals v u) :
    ∃ b, Strict b p ∧ up F d b = u := by
  obtain ⟨e⟩ := end_exists
  obtain ⟨b,hs,hb⟩ := assemble_exists d e hv
  exact ⟨b,hs,assemble_up e v hu he hs hb⟩

theorem solve_finite (p : ℕ) {u : Maps (Disc F (d+1))}
    (hu : Strict u p)
    (h : ∀ n (x : Slat.Cycle (Equipment F n p) (d+1)),
      lin (value (bundle F n p) u) x.val = 0) :
    ∃ b, Strict b p ∧ up F d b = u := by
  have hh (n : ℕ) := form_solve (p := d+1) (f := lin (value (bundle F n p) u))
    (fun x hx => h n ⟨x,hx⟩)
  choose g hg using hh
  let v : EndMap F p := fun n K => g n (Slat.N (atom K))
  have hv : NaturalEnd v := by
    intro n a K
    unfold v
    rw [atom_map,N_send]
  refine assemble_exact hu hv (fun n K hk => ?_)
  have hf : faces (v n) K = g n (Slat.N (faces atom K)) :=
    (faces_map ((g n).comp Slat.N).toAddMonoidHom atom K).symm
  have hx := hg n _ (N_graded (atom_degree hk))
  rw [bd_N,bd_eq,atom_raw,global_N (lin_global (value_move _ _)),
    lin_atom _ (value_empty _ _),value,ite_eq_left hk] at hx
  exact hf.trans hx

#print axioms assemble_up
#print axioms assemble_exact
#print axioms solve_finite

end WeightProof.Bases

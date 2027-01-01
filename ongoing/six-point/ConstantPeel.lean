import ConstantExtraction

/-!
The first constant block is available for any representation of rank less than the number of colours.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Constants

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]


variable (k : Type) [Field k] [Algebra k F] [IsAlgClosed k]

def FirstBlock (k : Type) [Field k] [Algebra k F] (f : G →* Single F n) : Prop :=
  ∃ (m t : ℕ) (he : n = m+t), 0 < m ∧ Begins (m := m) k (he ▸ f)

theorem first_at {f : G →* Single F n} {L : Submodule k (Vec F n)}
    (h : Atom (live f) L) (hf : L.FG) (e : Basis (Fin m) k L)
    (hp : 0 < m) (hm : m ≤ n) : FirstBlock k f := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨m,t,rfl,hp,begins h hf e⟩

theorem peel {f : G →* Single F n} (hn : 0 < n) (hf : Cofactor.Model k f) :
    FirstBlock k f := by
  obtain ⟨U,hfin,hj,hg⟩ := hf
  have hnz : U ≠ ⊥ := by
    intro h
    have hh := hj ⟨0,hn⟩
    rw [h,Submodule.mem_bot] at hh
    have he := congrFun hh ⟨0,hn⟩
    simp at he
  have hU : Invariant (live f) U := hg
  obtain ⟨L,hL,h⟩ := atom_exists hU hnz hfin
  let : FiniteDimensional k L := (Submodule.fg_iff_finiteDimensional L).mp hL
  let : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr h.2.1
  let m := finrank k L
  have hp : 0 < m := finrank_pos
  have hm : m ≤ n := by
    have hh := (atom_basis h hL (finBasis k L)).fintype_card_le_finrank
    simpa [Vec,m,finrank_pi] using hh
  exact first_at k h hL (finBasis k L) hp hm

theorem peel_faces (hf : Cofactor.Faces G d) (f : G →* Single F n)
    (hn : 0 < n) (h : n < d) :
    FirstBlock k f := peel k hn (Cofactor.of_faces k hf h f)

#print axioms first_at
#print axioms peel
#print axioms peel_faces

end WeightProof.Constants

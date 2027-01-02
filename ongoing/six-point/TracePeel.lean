import TraceFull

/-!
Either the matrices span every matrix or a strict nonzero invariant block can be extracted.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.TraceWords

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]


open WeightProof.Grid Stable WeightProof.Integral

variable {q l : ℕ}


open PolyRep WeightProof.Constants WeightProof.Coefficients
open scoped Pointwise

variable [Algebra k F] {f : G →* Single F n} {g : G →* Single F m}

variable {S : Set G} {a b : ℕ}

theorem full_or_split [IsAlgClosed F] (hn : 0 < n) (f : G →* Single F n) :
    Full f ∨ ∃ (m t : ℕ) (e : n = m+t), 0 < m ∧ 0 < t ∧ Begins (m := m) F (e ▸ f) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hi : Invariant (live f) (⊤ : Submodule F (Vec F n)) := fun _ _ _ => trivial
  have hf : (⊤ : Submodule F (Vec F n)).FG :=
    (Submodule.fg_iff_finiteDimensional _).mpr inferInstance
  obtain ⟨L,hL,h⟩ := atom_exists hi top_ne_bot hf
  by_cases hh : L = ⊤
  · subst L
    exact .inl (full h)
  let : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr h.2.1
  let m := finrank F L
  have hp : 0 < m := finrank_pos
  have hm : m < n := by
    have hu := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hh)
    simpa [Vec,m,finrank_pi] using hu
  obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le hm.le
  refine .inr ⟨m,t,he,hp,by omega,?_⟩
  have hh (n : ℕ) (f : G →* Single F n) (L : Submodule F (Vec F n))
      (h : Atom (live f) L) (hf : L.FG) (b : Basis (Fin m) F L)
      (e : n = m+t) : Begins (m := m) F (e ▸ f) := by
    subst n
    exact begins h hf b
  exact hh _ _ _ h hL (finBasis F L) he

#print axioms full_or_split

end WeightProof.TraceWords

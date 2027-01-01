import ConstantSymbols

/-!
A single representation over the constant field recovers every positive-degree symbol of a small representation.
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


open WeightProof.Grid Stable WeightProof.Integral

variable {q l : ℕ}


theorem peel_symbols {f g : G →* Single F (m+n)} (b : Single F (m+n))
    (he : ∀ t, b * f t = g t * b) (h : Preserves g) (hd : 0 < d) (x : Hom G d) :
    symbol f x = symbol (leftBlock h).toHomUnits x + symbol (rightBlock h).toHomUnits x := by
  rw [← symbol_join hd,symbol_apply,symbol_apply,fwd_conj f g b he,block_fwd h]

variable (k : Type) [Field k] [Algebra k F] [IsAlgClosed k]

def Descends (k : Type) [Field k] [Algebra k F] (f : G →* Single F n) : Prop :=
  ∃ r : G →* Single k n, ∀ (l : ℕ), 0 < l → ∀ x : Hom G l,
    symbol f x = symbol ((SquareGL.map (algebraMap k F) n).comp r) x

omit [IsAlgClosed k] in
theorem no_axes (f : G →* Single F 0) : Descends k f := by
  refine ⟨1,fun _ _ _ => ?_⟩
  have he : f = (SquareGL.map (algebraMap k F) 0).comp (1 : G →* Single k 0) := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    ext i
    exact Fin.elim0 i
  rw [he]

omit [IsAlgClosed k] in
theorem peel_step {f : G →* Single F (m+n)} (h : Begins (m := m) k f)
    (ih : ∀ g : G →* Single F n, Descends k g) :
    Descends k f := by
  obtain ⟨g,b,he,hp,r,hr⟩ := h
  obtain ⟨s,hs⟩ := ih (rightBlock hp).toHomUnits
  refine ⟨join r s,fun l hl x => ?_⟩
  rw [map_join,symbol_join hl,peel_symbols b he hp hl,hr,hs l hl]

theorem descend_faces (hf : Cofactor.Faces G d) (f : G →* Single F n) (hn : n < d) :
    Descends k f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact no_axes k f
    obtain ⟨m,t,rfl,hp,he⟩ := peel_faces k hf f (by omega) hn
    exact peel_step k he fun g => ih t (by omega) g (by omega)

#print axioms peel_symbols
#print axioms no_axes
#print axioms peel_step
#print axioms descend_faces

end WeightProof.Constants

import ConstantCoordinates

/-!
Extraction of a nonzero constant diagonal block after a change of basis.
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


theorem descend (a : k →+* F) (t : G →* Mat F m)
    (ht : ∀ g i j, t g i j ∈ Set.range a) :
    ∃ r : G →* Single k m, (SquareGL.map a m).comp r = t.toHomUnits := by
  choose v hv using ht
  let M (g) := Matrix.of (v g)
  have he (g) : a.mapMatrix (M g) = t g := Matrix.ext (hv g)
  have hh : Function.Injective (a.mapMatrix : Mat k m → Mat F m) :=
    Matrix.map_injective a.injective
  let f : G →* Mat k m :=
    { toFun := M
      map_one' := hh (by rw [he,map_one,map_one])
      map_mul' := fun g h => hh (by rw [he,map_mul,map_mul,he,he]) }
  exact ⟨f.toHomUnits,MonoidHom.ext fun g => Units.ext (he g)⟩

variable [Algebra k F] [IsAlgClosed k]

def Begins (k : Type) [Field k] [Algebra k F] (f : G →* Single F (m+n)) : Prop :=
  ∃ (g : G →* Single F (m+n)) (b : Single F (m+n)) (_ : ∀ t, b * f t = g t * b)
    (h : Preserves g) (r : G →* Single k m),
      (SquareGL.map (algebraMap k F) m).comp r = (leftBlock h).toHomUnits

theorem begins {f : G →* Single F (m+n)} {L : Submodule k (Vec F (m+n))}
    (hL : Atom (live f) L) (hf : L.FG) (e : Basis (Fin m) k L) :
    Begins (m := m) k f := by
  obtain ⟨b,hb⟩ := column_axes (atom_basis hL hf e)
  let g := (MulAut.conj b).toMonoidHom.comp f
  have hc : ∀ t, b * f t = g t * b := by
    intro t
    change b * f t = (b * f t * b⁻¹) * b
    rw [inv_mul_cancel_right]
  obtain ⟨h,hh⟩ := block (e := e) (b := b) hb hL.1 hc
  exact ⟨g,b,hc,h,descend _ _ hh⟩

#print axioms descend
#print axioms begins

end WeightProof.Constants

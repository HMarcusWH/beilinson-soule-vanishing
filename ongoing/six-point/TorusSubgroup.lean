import TorusEntries

/-! The diagonal group and compatibility with padding. -/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable

namespace WeightProof.Torus

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}

theorem axis_inv {g : SquareGL F r} (hg : OnAxis g) : OnAxis g⁻¹ := by
  intro i j h
  have he (k : Fin r) : g.val i i * (g⁻¹).val i k = if i = k then 1 else 0 := by
    rw [← axis_mul hg,mul_inv_cancel]
    exact Matrix.one_apply
  have hn : g.val i i ≠ 0 := by
    intro ht
    have hh := he i
    simp [ht] at hh
  exact (mul_eq_zero.mp ((he j).trans (ite_eq_right h))).resolve_left hn

def axis (F : Type) [Field F] (r : ℕ) : Subgroup (SquareGL F r) where
  carrier := {g | OnAxis g}
  one_mem' := by
    intro i j h
    change (1 : Mat F r) i j = _
    rw [Matrix.one_apply,ite_eq_right h]
  mul_mem' := by
    intro g h hg hh i j he
    rw [axis_mul (show OnAxis g from hg),(show OnAxis h from hh) _ _ he,mul_zero]
  inv_mem' := axis_inv

theorem axis_comm {g h : SquareGL F r} (hg : OnAxis g) (hh : OnAxis h) : g*h = h*g := by
  apply Units.ext
  ext i j
  rw [axis_mul hg,axis_mul hh]
  by_cases e : i = j
  · subst j
    rw [mul_comm]
  rw [hh i j e,hg i j e,mul_zero,mul_zero]

instance commAxis (F : Type) [Field F] (r : ℕ) : CommGroup (axis F r) where
  mul_comm g h := Subtype.ext (axis_comm g.property h.property)

theorem axis_pad (u : r ≤ n) {g : SquareGL F r} (hg : OnAxis g) :
    OnAxis (SquareGL.pad F u g) := by
  intro i j h
  rw [SquareGL.pad_val,Mat.pad_entry]
  split
  · exact hg _ _ (fun he => h (Fin.ext (congrArg (@Fin.val r) he)))
  · rfl

def includeAxis (F : Type) [Field F] (u : r ≤ n) : axis F r →* axis F n :=
  ((SquareGL.pad F u).comp (axis F r).subtype).codRestrict (axis F n)
    (fun g => axis_pad u g.property)

theorem axis_square_commutes (u : r ≤ n) :
    (axis F n).subtype.comp (includeAxis F u) = (SquareGL.pad F u).comp (axis F r).subtype :=
  MonoidHom.ext fun _ => rfl

#print axioms axis_inv
#print axioms axis_comm
#print axioms axis_pad
#print axioms axis_square_commutes

end WeightProof.Torus

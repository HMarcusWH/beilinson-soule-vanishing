import SlotRegular

/-!
Block-supported linear automorphisms and the quotient by finite-rank differences.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Socket

variable {R : Type} [Ring R]

open WeightProof.Pass

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]


theorem rev_val (g : Rˣ) : g.inv-1 = -(g.inv*(g.val-1)) := by
  rw [mul_sub,g.inv_val,mul_one,neg_sub]

theorem rev_val_right (g : Rˣ) : g.inv-1 = -((g.val-1)*g.inv) := by
  rw [sub_mul,g.val_inv,one_mul,neg_sub]

theorem wide_unit {g : (Op F V)ˣ} (hg : Wide (g.val-1)) : Proper g.val := by
  simpa only [sub_add_cancel] using proper_add (proper_wide hg) proper_one

theorem wide_rev {g : (Op F V)ˣ} (hg : Wide (g.val-1)) : Wide (g.inv-1) := by
  obtain ⟨n,h,k⟩ := hg
  refine ⟨n,?_,?_⟩
  · rw [rev_val_right g,← zero_sub,mul_sub,mul_zero,← mul_assoc,h]
  · rw [rev_val g,← zero_sub,sub_mul,zero_mul,mul_assoc,k]

theorem wide_times {g h : (Op F V)ˣ} (hg : Wide (g.val-1)) (hh : Wide (h.val-1)) :
    Wide ((g*h).val-1) := by
  have he : (g*h).val-1 = g.val*(h.val-1)+(g.val-1) := by
    rw [Units.val_mul,mul_sub,mul_one,← add_sub_assoc,sub_add_cancel]
  rw [he]
  exact wide_add ((wide_unit hg) _ hh).1 hg

def blocks (F V : Type) [Field F] [AddCommGroup V] [Module F V] : Subgroup (Op F V)ˣ where
  carrier := {g | Wide (g.val-1)}
  one_mem' := by change Wide (1-1 : Op F V); rw [sub_self]; exact wide_zero
  mul_mem' := fun hx hy => wide_times hx hy
  inv_mem' := fun hx => wide_rev hx

abbrev Big (F V : Type) [Field F] [AddCommGroup V] [Module F V] := ↥(blocks F V)

def small (F V : Type) [Field F] [AddCommGroup V] [Module F V] : Subgroup (Big F V) where
  carrier := {g | Tiny (g.val.val-1)}
  one_mem' := by change Tiny (1-1 : Op F V); rw [sub_self]; exact tiny_zero
  mul_mem' := by
    intro g h hg hh
    change Tiny (g.val.val*h.val.val-1)
    have he : g.val.val*h.val.val-1 = g.val.val*(h.val.val-1)+(g.val.val-1) := by
      rw [mul_sub,mul_one,← add_sub_assoc,sub_add_cancel]
    rw [he]
    exact tiny_add (mul_tiny _ hh) hg
  inv_mem' := by
    intro g hg
    change Tiny (g.val.inv-1)
    rw [rev_val]
    exact tiny_neg (mul_tiny _ hg)

instance normal_small : (small F V).Normal where
  conj_mem := by
    intro a ha g
    change Tiny (g.val.val*a.val.val*g.val.inv-1)
    have hh : g.val.val*a.val.val*g.val.inv-1=g.val.val*(a.val.val-1)*g.val.inv := by
      rw [mul_sub,mul_one,sub_mul,g.val.val_inv]
    rw [hh]
    exact tiny_mul (mul_tiny _ ha) _

abbrev Out (F V : Type) [Field F] [AddCommGroup V] [Module F V] := Big F V ⧸ small F V

def collapse (F V : Type) [Field F] [AddCommGroup V] [Module F V] : Big F V →* Out F V :=
  QuotientGroup.mk' (small F V)

theorem onto : Function.Surjective (collapse F V) :=
  QuotientGroup.mk'_surjective _

theorem collapse_kernel : (collapse F V).ker = small F V :=
  QuotientGroup.ker_mk' _

theorem collapse_eq {g h : Big F V} :
    collapse F V g = collapse F V h ↔ Tiny (g.val.val-h.val.val) := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker,collapse_kernel]
  change Tiny (g.val.val*h.val.inv-1) ↔ _
  constructor
  · intro hx
    simpa only [sub_mul,mul_assoc,h.val.inv_val,mul_one,one_mul]
      using tiny_mul hx h.val.val
  · intro hx
    simpa only [sub_mul,h.val.val_inv] using tiny_mul hx h.val.inv

#print axioms rev_val
#print axioms rev_val_right
#print axioms wide_unit
#print axioms wide_rev
#print axioms wide_times
#print axioms onto
#print axioms collapse_kernel
#print axioms collapse_eq

end WeightProof.Socket

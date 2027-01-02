import TorusCircuits

/-! A detected loop group cannot be diagonalized on any finite cover. -/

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

open WeightProof.Anchor

def Split (f : G →* SquareGL F r) : Prop :=
  ∃ (s : ℕ) (u : r ≤ s) (b : SquareGL F s) (g : G →* axis F s),
    ∀ a, b * SquareGL.pad F u (f a) = (g a).val * b

theorem split_conj {f : G →* SquareGL F r} (b : SquareGL F r)
    (h : ∀ a, OnAxis (b * f a * b⁻¹)) : Split f := by
  let g : G →* SquareGL F r := (MulAut.conj b).toMonoidHom.comp f
  refine ⟨r,le_rfl,b,g.codRestrict (axis F r) (fun a => h a),?_⟩
  intro a
  change b * SquareGL.pad F le_rfl (f a) = b * f a * b⁻¹ * b
  rw [SquareGL.pad_refl,MonoidHom.id_apply,inv_mul_cancel_right]

theorem split_image {f : G →* SquareGL F r} (hs : Split f)
    {x : Chain G} (hx : x ∈ Cycle _ d) : push f x ∈ toral F d r := by
  obtain ⟨s,u,b,g,h⟩ := hs
  refine ⟨s,u,?_⟩
  rw [push_push]
  refine (atStage_iff (push_cycle _ hx)).mpr ⟨fwd d g (cl d ⟨x,hx⟩),?_⟩
  rw [fwd_fwd]
  exact DFunLike.congr_fun (fwd_conj ((SquareGL.pad F u).comp f)
    ((axis F s).subtype.comp g) b h) (cl d ⟨x,hx⟩)

theorem no_split {K : Subgroup (SquareGL F r)} (h : Detected (toral F d r) K d m)
    (L : Subgroup K) [L.FiniteIndex] : ¬ Split (K.subtype.comp L.subtype) := by
  obtain ⟨t,ht,hn,_⟩ := detect_cover boundary_toral h L
  exact fun hs => hn (split_image hs ht)

theorem no_toral_cover {K : Subgroup (SquareGL F r)} (h : Detected (toral F d r) K d m)
    (L : Subgroup K) [L.FiniteIndex] (b : SquareGL F r) :
    ∃ a : L, ¬ OnAxis (b * a.val.val * b⁻¹) := by
  by_contra! hh
  exact no_split h L (split_conj b hh)

theorem detectable {K : Subgroup (SquareGL F r)} (h : Detected (toral F d r) K d m) :
    Detected (dying F d r) K d m := by
  obtain ⟨t,ht,hn,hs⟩ := h
  exact ⟨t,ht,fun h => hn (dying_toral h),hs⟩

#print axioms split_conj
#print axioms split_image
#print axioms no_split
#print axioms no_toral_cover
#print axioms detectable

end WeightProof.Torus

import FlagBlocks
import TorusVirtual

/-! Any simultaneously triangularizable finite cover fails detection,
even when the individual class is not primitive. -/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable

namespace WeightProof.Flag

variable {G H I J P Q : Type} {d p q : ℕ}

open WeightProof.Shear WeightProof.Modular WeightProof.Torus

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}

variable {w : Fin r → ℕ} {f : G →* SquareGL F r} {k : ℕ}

open WeightProof.Anchor

def Triangular (f : G →* SquareGL F r) : Prop :=
  ∃ (s : ℕ) (u : r ≤ s) (b : SquareGL F s) (g : G →* SquareGL F s),
    Upper Fin.val g ∧ ∀ a, b * SquareGL.pad F u (f a) = g a * b

theorem triangular_conj (b : SquareGL F r)
    (h : ∀ a (i j : Fin r), j.val < i.val → (b * f a * b⁻¹).val i j = 0) : Triangular f := by
  let g : G →* SquareGL F r := (MulAut.conj b).toMonoidHom.comp f
  refine ⟨r,le_rfl,b,g,h,?_⟩
  intro a
  change b * SquareGL.pad F le_rfl (f a) = b * f a * b⁻¹ * b
  rw [SquareGL.pad_refl,MonoidHom.id_apply,inv_mul_cancel_right]

theorem triangular_image (hs : Triangular f) {x : Chain G} (hx : x ∈ Cycle _ d) :
    push f x ∈ toral F d r := by
  obtain ⟨s,u,b,g,hg,h⟩ := hs
  obtain ⟨g',hg',e⟩ := triangular_fwd hg
  let t := g'.codRestrict (axis F s) (fun a => hg' a)
  refine ⟨s,u,?_⟩
  rw [push_push]
  refine (atStage_iff (push_cycle _ hx)).mpr ⟨fwd d t (cl d ⟨x,hx⟩),?_⟩
  rw [fwd_fwd,show (axis F s).subtype.comp t = g' from MonoidHom.ext fun _ => rfl,e]
  exact DFunLike.congr_fun (fwd_conj ((SquareGL.pad F u).comp f) g b h) (cl d ⟨x,hx⟩)

theorem no_flag {K : Subgroup (SquareGL F r)} (h : Detected (toral F d r) K d m)
    (L : Subgroup K) [L.FiniteIndex] : ¬ Triangular (K.subtype.comp L.subtype) := by
  obtain ⟨t,ht,hn,_⟩ := detect_cover boundary_toral h L
  exact fun hs => hn (triangular_image hs ht)

theorem below_diagonal {K : Subgroup (SquareGL F r)} (h : Detected (toral F d r) K d m)
    (L : Subgroup K) [L.FiniteIndex] (b : SquareGL F r) :
    ∃ (a : L) (i j : Fin r), j.val < i.val ∧ (b * a.val.val * b⁻¹).val i j ≠ 0 := by
  by_contra! hh
  exact no_flag h L (triangular_conj b hh)

theorem detects_blocks {K : Subgroup (SquareGL F r)} (h : Detected (toral F d r) K d m)
    (L : Subgroup K) [L.FiniteIndex] (hup : Upper w (K.subtype.comp L.subtype)) :
    ∃ (g : L →* SquareGL F r) (z : Chain L), z ∈ Cycle L d ∧
      (∀ a i j, (g a).val i j = if w i = w j then a.val.val.val i j else 0) ∧
      push g z ∉ toral F d r ∧ z.support.card ≤ Nat.card (K ⧸ L) * m := by
  obtain ⟨g,hg,hf⟩ := flag_fwd hup
  obtain ⟨t,ht,hn,hc⟩ := detect_cover boundary_toral h L
  refine ⟨g,t,ht,hg,?_,hc⟩
  have he := DFunLike.congr_fun (hf d) (cl d ⟨t,ht⟩)
  rw [fwd_cl,fwd_cl,← sub_eq_zero,← map_sub,cl_zero] at he
  intro hm
  have he' : push g t - push (K.subtype.comp L.subtype) t ∈ Boundary _ d := he
  have hv := (toral F d r).sub_mem hm (boundary_toral he')
  rw [sub_sub_cancel] at hv
  exact hn hv

#print axioms triangular_conj
#print axioms triangular_image
#print axioms no_flag
#print axioms below_diagonal
#print axioms detects_blocks

end WeightProof.Flag

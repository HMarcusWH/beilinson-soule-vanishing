import FrameProjection
import FrameAvoid

/-!
Unconditional applicability of the exchange criterion to ordered
frames over an infinite field in degrees below the ambient dimension.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open Matrix Module WeightProof.Polar

variable {F : Type} [Field F] {m : ℕ}

theorem swap_hom {B : Design G V} {t : G} {L : List V}
    (ht : move B t L = flip L) :
    ∃ σ : fixers B L →* fixers B L, Shear.Acts t σ := by
  let f := (MulAut.conj t⁻¹).toMonoidHom.comp (fixers B L).subtype
  have he (a : fixers B L) : t⁻¹ * a.val * t = f a := by
    change _ = t⁻¹ * a.val * (t⁻¹)⁻¹
    rw [inv_inv]
  have hm (a : fixers B L) : f a ∈ fixers B L := by
    have ha : move B a.val L = L := a.property
    have hh : move B t⁻¹ L = flip L := by
      have hh := move_flip B t⁻¹ (move B t L)
      rw [← move_mul,mul_inv_cancel,move_one,ht,flip_invol] at hh
      exact hh.symm
    change move B (f a) L = L
    rw [← he,move_mul,move_mul,hh,← move_flip,ha,← move_flip,ht,flip_invol]
  exact ⟨f.codRestrict _ hm,he⟩

theorem swap_standard (F : Type) [Field F] {A : List (Fin n)} (hn : A.Nodup)
    (hp : 2 ≤ A.length) (q : ℕ) : Swap (vectors F n) q (axes F A) := by
  match A with
  | [] | [_] => simp at hp
  | i::j::A =>
    obtain ⟨t,ht,he⟩ := exchange_axes F hn
    obtain ⟨σ,ha⟩ := swap_hom ht
    exact ⟨t,σ,ht,ha,fixed_action F (complement_fixing F _) he ha q⟩

theorem choose_axes {p n : ℕ} (h : p ≤ n) : ∃ A : List (Fin n), A.Nodup ∧ A.length = p := by
  let f : Fin p → Fin n := Fin.castLE h
  have hf : Function.Injective f := fun a b he => Fin.ext (congrArg (fun z : Fin n => z.val) he)
  refine ⟨List.ofFn f,List.nodup_iff_injective_get.mpr ?_,List.length_ofFn⟩
  intro i j he
  rw [List.get_ofFn,List.get_ofFn] at he
  exact Fin.ext (congrArg (fun z : Fin p => z.val) (hf he))

theorem vector_exchanges (F : Type) [Field F] (hd : d < n) :
    Exchanges (vectors F n) d := by
  intro p q hp he
  obtain ⟨A,hA,hp'⟩ := choose_axes (by omega : p ≤ n)
  subst p
  exact ⟨axes F A,axes_base F hA,swap_standard F hA hp q⟩

theorem last_base (F : Type) [Field F] (n : ℕ) :
    Base (vectors F (n+1)) 1 (axes F [Fin.last n]) :=
  axes_base F (by simp)

theorem last_spans [Infinite F] (hd : 0 < d) (hn : d ≤ n)
    {W : Submodule ℚ (Chain (Single F (n+1)))} (hw : Boundary _ d ≤ W)
    (hi : ∀ z ∈ Cycle (fixers (vectors F (n+1)) (axes F [Fin.last n])) d,
      push (fixers (vectors F (n+1)) (axes F [Fin.last n])).subtype z ∈ W) :
    Cycle _ d ≤ W :=
  stabilizer_span hd (rows_room F (by omega)) (vector_exchanges F (by omega))
    (last_base F n) hw hi

#print axioms swap_hom
#print axioms swap_standard
#print axioms choose_axes
#print axioms vector_exchanges
#print axioms last_base
#print axioms last_spans

end WeightProof.Frame

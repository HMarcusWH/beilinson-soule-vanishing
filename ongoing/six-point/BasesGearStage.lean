import BasesGear

/-!
Every equality of stable displays is witnessed by finitely many signed matrices after padding.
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


theorem row_eventually {x : I → Single F n} {y : I → Single F m} (h : row x = row y) :
    ∃ t, ∀ k ≥ t, ∀ (hn : n ≤ k) (hm : m ≤ k),
      Related (signs F k) (SquareGL.pad F hn ∘ x) (SquareGL.pad F hm ∘ y) := by
  obtain ⟨t,a,b,e⟩ := showAt_iff.mp h
  exact ⟨t,fun _ hu _ _ => agree_more e hu⟩

theorem display_eventually {K : List (Equipment F n p)} {L : List (Equipment F m p)}
    (he : display d (bundle F n p) K = display d (bundle F m p) L) :
    ∃ t, ∀ k ≥ t, ∀ (hn : n ≤ k) (hm : m ≤ k),
      Related (gears F k p) (atFin d (K.map (raiseGear F p hn)))
        (atFin d (L.map (raiseGear F p hm))) := by
  rw [display_apply,display_apply,List.ofFn_injective.eq_iff] at he
  choose t ht using fun j => row_eventually (congrFun he j)
  refine ⟨Finset.univ.sup t,fun k hk hn hm => ?_⟩
  rw [atFin_map,atFin_map]
  apply gear_rel
  intro j
  exact ht j k (le_trans (Finset.le_sup (f := t) (Finset.mem_univ j)) hk) hn hm

theorem gear_fixed {K : List (Equipment F n p)} (hk : K.length = d+1)
    (u : Maps (Disc F d)) (f : List (Equipment F n p) → ℚ)
    (he : ∀ L : List (Equipment F n p), L.length = d+1 → f L = u (display d (bundle F n p) L)) :
    mix (gears F n p) f K = u (display d (bundle F n p) K) := by
  have ha := atFin_back hk
  conv_lhs => rw [← ha]
  apply mix_fixed
  intro y hy
  have h : Related (gears F n p) y (atFin d K) := by
    refine ⟨1,fun i => ?_⟩
    rw [mul_one]
    exact hy i
  rw [he _ List.length_ofFn,gear_display h,ha]

#print axioms row_eventually
#print axioms display_eventually
#print axioms gear_fixed

end WeightProof.Bases

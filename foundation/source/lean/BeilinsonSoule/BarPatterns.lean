module

public import BeilinsonSoule.BarRatios
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Finset.Powerset

/-!
A single product group supplies all fillings for one finite pattern.
Its projections are homomorphisms. The reverse lifts of the input
ratios need only be functions on a finite set.
-/

@[expose] public section

noncomputable section

namespace BeilinsonSoule.Bar

open Finset Classical

universe u v

structure Realization (I : Type v) where
  Car : Type u
  group : Group Car
  letter : I → Car

attribute [instance] Realization.group

variable {I : Type v} {N L : ℕ}

abbrev Pattern (I : Type v) := Finset ((I × I) × (I × I))

def table (t : Finset I) := (t ×ˢ t) ×ˢ (t ×ˢ t)

def ratio (a : Realization I) (x : I × I) := (a.letter x.1)⁻¹ * a.letter x.2

def pattern (t : Finset I) (a : Realization I) : Pattern I :=
  (table t).filter (fun x => ratio a x.1 = ratio a x.2)

theorem respects {t : Finset I} {a b : Realization I} (eq : pattern t a = pattern t b)
    {i j k l : I} (hi : i ∈ t) (hj : j ∈ t) (hk : k ∈ t) (hl : l ∈ t)
    (e : ratio a (i,j) = ratio a (k,l)) : ratio b (i,j) = ratio b (k,l) := by
  have m : ((i,j),(k,l)) ∈ pattern t a :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hi,hj⟩,mem_product.mpr ⟨hk,hl⟩⟩,e⟩
  rw [eq] at m
  exact (mem_filter.mp m).2

def Supplies (N B : ℕ) (s : Finset (List I)) (a : Realization I) :=
  ∃ A : Finset (List a.Car), A.card ≤ B ∧
    ∀ z : Chain I, z.support ⊆ s → Cycle N (push a.letter z) →
      ∃ h, h.support ⊆ A ∧ Solves N (push a.letter z) h

theorem Supplies.increase {a : Realization I} {s : Finset (List I)} {B C : ℕ}
    (h : Supplies N B s a) (le : B ≤ C) : Supplies N C s a := by
  obtain ⟨A, size, e⟩ := h
  exact ⟨A, size.trans le, e⟩

theorem one_pattern [Nonempty I] (t : Finset I) (s : Finset (List I)) (r : Pattern I)
    (p : 0 < L) (letters : ∀ w ∈ s, WithLetters t w)
    (len : ∀ w ∈ s, w.length = N) (small : s.card < 2 ^ L) (sizeN : 96*L^4 ≤ N) :
    ∃ B, ∀ a : Realization.{u,v} I, pattern t a = r → Supplies N B s a := by
  let J := {a : Realization.{u,v} I // pattern t a = r}
  let H := (j : J) → j.val.Car
  let c : I → H := fun i j => j.val.letter i
  have sl : ∀ w ∈ s.image (List.map c), w.length = N := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact (List.length_map _).trans (len _ hv)
  obtain ⟨A, ok⟩ := common (s.image (List.map c)) p sl (card_image_le.trans_lt small) sizeN
  refine ⟨A.card, ?_⟩
  intro a ha
  let j : J := ⟨a,ha⟩
  let pr : H →* a.Car := { toFun := fun x => x j, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let hit := fun (x : a.Car) (q : I × I) => q.1 ∈ t ∧ q.2 ∈ t ∧ ratio a q = x
  let sel := fun x => Classical.epsilon (hit x)
  let f : a.Car → H := fun x i => ratio i.val (sel x)
  have liftRatios : Ratios t a.letter c f := by
    intro i hi k hk
    have e : hit (ratio a (i,k)) (sel (ratio a (i,k))) :=
      Classical.epsilon_spec (show ∃ q, hit (ratio a (i,k)) q from ⟨(i,k),hi,hk,rfl⟩)
    funext l
    exact respects (ha.trans l.property.symm) e.1 e.2.1 hi hk e.2.2
  refine ⟨A.image (List.map pr), card_image_le, ?_⟩
  intro z sub cy
  have use : Over (WithLetters t) z := fun w hw => letters w (sub hw)
  have lengthZ : Len N z := fun w hw => len w (sub hw)
  have cycle := ratios_cycle liftRatios use lengthZ cy
  obtain ⟨h,hh,sol⟩ := ok _ (push_support sub c) cycle
  refine ⟨_, push_support hh pr, ?_⟩
  have ret := solves_hom sol pr
  rw [push_comp] at ret
  exact ret

/-- The common size is independent of every realization and all coefficients. -/
theorem templates [Nonempty I] (t : Finset I) (s : Finset (List I))
    (p : 0 < L) (letters : ∀ w ∈ s, WithLetters t w)
    (len : ∀ w ∈ s, w.length = N) (small : s.card < 2 ^ L) (sizeN : 96*L^4 ≤ N) :
    ∃ B, ∀ a : Realization.{u,v} I, Supplies N B s a := by
  have collect : ∀ T : Finset (Pattern I),
      ∃ B, ∀ a : Realization.{u,v} I, pattern t a ∈ T → Supplies N B s a := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0,fun _ e => (notMem_empty _ e).elim⟩
    | @insert r T _ ih =>
      obtain ⟨b,h⟩ := ih
      obtain ⟨c,k⟩ := one_pattern.{u,v} t s r p letters len small sizeN
      refine ⟨max b c, ?_⟩
      intro a ha
      rcases mem_insert.mp ha with e | e
      · exact (k a e).increase (le_max_right _ _)
      · exact (h a e).increase (le_max_left _ _)
  obtain ⟨B,h⟩ := collect (table t).powerset
  exact ⟨B,fun a => h a (mem_powerset.mpr (filter_subset _ _))⟩

end BeilinsonSoule.Bar

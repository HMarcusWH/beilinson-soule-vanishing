module

public import BeilinsonSoule.FareySymbol

/-!
Arbitrary rational values on transcendental involutive configurations
can be fitted by an alternating cochain on quadruples, provided that
the two elementary symmetries hold. The construction is simultaneous,
using algebraic extension of linear functionals on finite vectors.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Farey

open Finset
open scoped Classical

variable {F : Type*} [Field F] [CharZero F]

def Symmetries (b : F → ℚ) : Prop :=
  (∀ x, Transcendental ℚ x → b (-x) = b x) ∧
  (∀ x, Transcendental ℚ x → b x⁻¹ = -b x)

abbrev Functional (F : Type*) := (F →₀ ℚ) →ₗ[ℚ] ℚ

theorem same {b : F → ℚ} (hb : Symmetries b) (l : Functional F) (x : F)
    (ht : Transcendental ℚ x) (e : l (row x) = b x) (y : F) (h : y ∈ cluster x) :
    l (row y) = b y := by
  have ti : Transcendental ℚ (x⁻¹) := trans_cluster (by simp [cluster]) ht
  rcases (mem_cluster ..).mp h with rfl|rfl|rfl|rfl
  · exact e
  · rw [neg,hb.1 x ht,e]
  · rw [inv,map_neg,hb.2 x ht,e]
  · rw [neg,hb.1 _ ti,inv,map_neg,hb.2 x ht,e]

theorem finite_fit {b : F → ℚ} (hb : Symmetries b) (s : Finset F) (hs : Window s) :
    ∃ l : Functional F, ∀ x ∈ s, l (row x) = b x := by
  by_cases ne : s.Nonempty
  · obtain ⟨x,hx,max⟩ := terminal s ne hs.good
    obtain ⟨p,hp⟩ := hs.pivot hx max
    obtain ⟨f,hf⟩ := finite_fit hb (s \ cluster x) (hs.remaining x)
    let l : Functional F := f + ((b x-f (row x))/2) • Finsupp.lapply (-x)
    have e : l (row x) = b x := by
      change f (row x) + ((b x-f (row x))/2) * row x (-x) = b x
      rw [p]
      ring
    refine ⟨l,fun y hy => ?_⟩
    by_cases h : y ∈ cluster x
    · exact same hb l x (hs.good x hx) e y h
    · have a := mem_sdiff.mpr ⟨hy,h⟩
      change f (row y) + ((b x-f (row x))/2) * row y (-x) = b y
      rw [hp y a,hf y a,mul_zero,add_zero]
  · exact ⟨0,fun x hx => (ne ⟨x,hx⟩).elim⟩
termination_by s.card
decreasing_by
  exact card_lt_card ⟨sdiff_subset,fun e => (mem_sdiff.mp (e hx)).2 (self x)⟩

theorem fit {b : F → ℚ} (hb : Symmetries b) :
    ∃ l : Functional F, ∀ x : F, Transcendental ℚ x → l (row x) = b x := by
  let T := {x : F // Transcendental ℚ x}
  have hw (s : Finset T) : Window (s.biUnion fun t => cluster t.val) := by
    constructor
    · intro x hx
      obtain ⟨t,_,hy⟩ := mem_biUnion.mp hx
      exact trans_cluster hy t.property
    · intro x hx y hy
      obtain ⟨t,ht,he⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨t,ht,by rwa [← cluster_eq he]⟩
  have hi (s : Finset T) : ∃ l : Functional F, ∀ t ∈ s, l (row t.val) = b t.val := by
    obtain ⟨l,hl⟩ := finite_fit hb _ (hw s)
    exact ⟨l,fun t ht => hl t.val (mem_biUnion.mpr ⟨t,ht,self _⟩)⟩
  obtain ⟨l,hl⟩ := Angle.interpolate (fun t : T => row t.val) (fun t : T => b t.val) hi
  exact ⟨l,fun x hx => hl ⟨x,hx⟩⟩

theorem normalize {b : F → ℚ} (hb : Symmetries b) :
    ∃ c : F → ℚ, (∀ x, IsAlgebraic ℚ x → c x = 0) ∧
      (∀ x, c x⁻¹ = -c x) ∧ (∀ x, c (1-x) = -c x) ∧
      ∀ x, Transcendental ℚ x → 2*(c x+c (-x)) - c (x^2) = b x := by
  obtain ⟨l,hl⟩ := fit hb
  let c (x : F) := if Transcendental ℚ x then l (symbol x) else 0
  have off (x : F) (e : IsAlgebraic ℚ x) : c x = 0 := ite_eq_right (fun h => h e)
  have on (x : F) (e : Transcendental ℚ x) : c x = l (symbol x) := ite_eq_left e
  refine ⟨c,off,?_,?_,?_⟩
  · intro x
    by_cases h : IsAlgebraic ℚ x
    · rw [off x h,off _ h.inv,neg_zero]
    · have h' : Transcendental ℚ x⁻¹ := fun e => h (by simpa using e.inv)
      rw [on _ h',on _ h,symbol_inv,map_neg]
  · intro x
    by_cases h : IsAlgebraic ℚ x
    · rw [off x h,off _ (isAlgebraic_one.sub h),neg_zero]
    · have h' : Transcendental ℚ (1-x) := fun e => h (by simpa using isAlgebraic_one.sub e)
      have ht : Transcendental ℚ x := h
      have ne : x ≠ 1 := fun e => h (e ▸ isAlgebraic_one)
      rw [on _ h',on _ ht,symbol_sub x ht.ne_zero ne,map_neg]
  · intro x hx
    have h' : Transcendental ℚ (-x) := fun e => hx (by simpa using e.neg)
    rw [on _ hx,on _ h',on _ (hx.pow (by decide : 0 < 2)),← hl x hx,row]
    simp [mul_add]

end BeilinsonSoule.Farey

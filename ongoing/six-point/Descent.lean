import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
The field condition in Descent.md is expressed by the predicate good t a b c d.
For a six-tuple t, point d lies in the base line in the frame indexed by a,b,c.
No assertion about a particular field or finite orbit enumeration is assumed
inside the frame argument. The final theorem takes the finite cover test as input.
-/

namespace SixPoint.Descent

abbrev Slot := Fin 6
variable {T R : Type*}

def Frame (a b c : Slot) : Prop := a ≠ b ∧ b ≠ c ∧ c ≠ a

variable (good : T → Slot → Slot → Slot → Slot → Prop)

def Based (t : T) : Prop :=
  ∃ a b c, Frame a b c ∧ ∀ d, good t a b c d

def Face (t : T) (i : Slot) : Prop :=
  ∀ a b c, Frame a b c → a ≠ i → b ≠ i → c ≠ i → ∀ d, d ≠ i → good t a b c d

private theorem shared : ∀ i j : Slot, ∃ a b c, Frame a b c ∧
    a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ a ≠ j ∧ b ≠ j ∧ c ≠ j := by
  unfold Frame
  decide +kernel

theorem two_faces {t : T} {i j : Slot} (hi : Face good t i)
    (hj : Face good t j) (hne : i ≠ j) : Based good t := by
  obtain ⟨a,b,c,h,ai,bi,ci,aj,bj,cj⟩ := shared i j
  refine ⟨a,b,c,h,fun d => ?_⟩
  by_cases e : d = i
  · exact hj a b c h aj bj cj d (e ▸ hne)
  · exact hi a b c h ai bi ci d e

/- col includes the rational coefficient. Its coordinates retain only base orbits. -/
variable (col : T → R →₀ ℚ) (key : T → Slot → R)
    (occurs : ∀ t r, r ∈ (col t).support → ∃ i, Face good t i ∧ key t i = r)

include key occurs in
theorem foreign_support (t : T) (h : ¬ Based good t) : (col t).support.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro r hr s hs
  obtain ⟨i,hi,rfl⟩ := occurs t r hr
  obtain ⟨j,hj,rfl⟩ := occurs t s hs
  have e : i = j := by
    by_contra hn
    exact h (two_faces good hi hj hn)
  rw [e]

include key occurs in
theorem projected_support (ts : List T) (h : ∀ t ∈ ts, ¬ Based good t) :
    (ts.map col).sum.support.card ≤ ts.length := by
  classical
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h₁ := foreign_support good col key occurs t (h t (by simp))
    have h₂ := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    refine (Finset.card_le_card Finsupp.support_add).trans ?_
    exact (Finset.card_union_le _ _).trans (by omega)

variable {W : Type*} [AddCommGroup W] (d : (R →₀ ℚ) →+ W)

/-- At most n base columns, with their chosen coefficients. -/
def Fills (z : R →₀ ℚ) (n : ℕ) : Prop :=
  ∃ us : List T, (∀ t ∈ us, Based good t) ∧ (us.map col).sum = z ∧ us.length ≤ n

private theorem split (ts : List T) :
    ∃ us vs : List T, (∀ t ∈ us, Based good t) ∧ (∀ t ∈ vs, ¬ Based good t) ∧
      (us.map col).sum + (vs.map col).sum = (ts.map col).sum ∧
      us.length + vs.length = ts.length := by
  classical
  induction ts with
  | nil => exact ⟨[], [], by simp⟩
  | cons t ts ih =>
    obtain ⟨us,vs,hu,hv,he,hl⟩ := ih
    by_cases h : Based good t
    · exact ⟨t::us, vs, by simp [h]; exact hu, hv, by simp [add_assoc, he], by simp; omega⟩
    · exact ⟨us, t::vs, hu, by simp [h]; exact hv,
        by simp only [List.map_cons, List.sum_cons]; rw [add_left_comm, he], by simp; omega⟩

include key occurs in
/-- Replacing foreign terms never increases the support when every base
cycle can be filled at cost at most the size of its own support. -/
theorem descend (closed : ∀ t, Based good t → d (col t) = 0)
    (cover : ∀ z, d z = 0 → Fills good col z z.support.card)
    (ts : List T) (cycle : d (ts.map col).sum = 0) :
    Fills good col (ts.map col).sum ts.length := by
  obtain ⟨us,vs,hu,hv,he,hl⟩ := split good col ts
  rw [← he, map_add] at cycle
  have hd : d (us.map col).sum = 0 := by
    rw [map_list_sum, List.map_map]
    exact List.sum_eq_zero (by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      exact closed t (hu t ht))
  rw [hd, zero_add] at cycle
  obtain ⟨ws,hw,hw',hwlen⟩ := cover _ cycle
  have hcount := projected_support good col key occurs vs hv
  refine ⟨us ++ ws, ?_, ?_, ?_⟩
  · intro t ht
    exact (List.mem_append.mp ht).elim (hu t) (hw t)
  · rw [List.map_append, List.sum_append, hw', he]
  · rw [List.length_append]
    omega

#print axioms two_faces
#print axioms foreign_support
#print axioms projected_support
#print axioms descend
end SixPoint.Descent

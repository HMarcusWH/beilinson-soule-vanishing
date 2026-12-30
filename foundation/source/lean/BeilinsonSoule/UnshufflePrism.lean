module

public import BeilinsonSoule.UnshuffleFinite

/-!
The prism on a cycle with all restrictions zero. A generating step is the
difference of the two faces obtained by doubling one label. Order the two
copies consecutively. Every other face vanishes as an entire function.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Unshuffle

open PathCone
universe u

variable {F : Type u} [Field F] {α β : Type*}

def second [DecidableEq α] (a i : α) : Option α := if i = a then none else some i

/-- A finite sum of differences of two neighboring faces. -/
inductive Joined [DecidableEq α] : (List α → F) → (List α → F) → Prop where
  | refl (f : List α → F) : Joined f f
  | trans {f g h} : Joined f g → Joined g h → Joined f h
  | pair (a : α) (B : List (Option α) → F) (law : Law B) (finite : FiniteWord B)
      (rest : ∀ i : α, i ≠ a → ∀ w, some i ∉ w → B w = 0) :
      Joined (fun t => B (t.map some)) (fun t => B (t.map (second a)))

variable (c : Scale F)

theorem avoid (l : β → α) (b : β → Bool) {f : List α → F} (h : Full f)
    (a : α) (w : List β) (hw : a ∉ w.map l) (u v : List α) (hu : a ∉ u)
    (hv : a ∉ v) : walk c l b (base f) w u v = 0 := by
  induction w generalizing u v with
  | nil => exact h _ a (by simp [hu, hv])
  | cons i w ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hw
    have hu' : a ∉ u ++ [l i] := by simp [hu, hw.1]
    have hv' : a ∉ v ++ [l i] := by simp [hv, hw.1]
    cases e : b i <;> simp [walk, act, e, ih hw.2 _ _ hu' hv,
      ih hw.2 _ _ hu hv', ih hw.2 _ _ hu' hv']

theorem full (b : α → Bool) {f : List α → F} (h : Full f) : Full (out c id b f) := by
  intro w a ha
  exact avoid c id b h a w (by simpa) [] [] (by simp) (by simp)

theorem face (l : β → α) (b : β → Bool) (z : α → β) (e : l ∘ z = id)
    (f : List α → F) :
    (fun t : List α => out c l b f (t.map z)) = out c id (b ∘ z) f := by
  funext t
  unfold out
  rw [walkMap, e]

variable [CharZero F] [DecidableEq α] {f : List α → F}

theorem one (law : Law f) (fac : Full f) (fin : FiniteWord f) (b : α → Bool) (i : α)
    (x : Bool) : Joined (out c id b f) (out c id (Function.update b i x) f) := by
  let l : Option α → α := fun o => o.getD i
  let z : Option α → Bool := fun o => o.elim x b
  have rest (j : α) (hj : j ≠ i) (w : List (Option α)) (hw : some j ∉ w) :
      out c l z f w = 0 := by
    refine avoid c l z fac j w ?_ [] [] (by simp) (by simp)
    intro hm
    obtain ⟨o, ho, he⟩ := List.mem_map.mp hm
    cases o with
    | none => exact hj he.symm
    | some a =>
      change a = j at he
      exact hw (he ▸ ho)
  have e : l ∘ second i = id := by
    funext j
    by_cases h : j = i <;> simp [second, h, l]
  have z' : z ∘ second i = Function.update b i x := by
    funext j
    by_cases h : j = i <;> simp [second, h, z, Function.update]
  have u := Joined.pair i (out c l z f) (output c l z law) (finite c l z fin) rest
  rw [face c _ _ _ (show l ∘ some = id from rfl), face c _ _ _ e, z'] at u
  exact u

theorem many (law : Law f) (fac : Full f) (fin : FiniteWord f)
    (Z : Finset α) (u v : α → Bool) (agr : ∀ i, i ∉ Z → u i = v i) :
    Joined (out c id u f) (out c id v f) := by
  induction Z using Finset.induction_on generalizing u with
  | empty =>
    have e : u = v := funext (fun i => agr i (by simp))
    rw [e]
    exact .refl _
  | @insert i Z _ ih =>
    apply Joined.trans (one c law fac fin u i (v i))
    apply ih
    intro j hj
    by_cases h : j = i
    · simp [h]
    · rw [Function.update_of_ne h]
      exact agr j (by simp [h, hj])

theorem prism [Fintype α] (law : Law f) (fac : Full f) (fin : FiniteWord f) :
    Joined (sumOp c f) (fun w => f (w ++ w)) := by
  have e : prodOp c f = fun w => f (w ++ w) := funext (adams c law)
  rw [← e]
  exact many c law fac fin Finset.univ _ _ (by simp)

end BeilinsonSoule.Unshuffle

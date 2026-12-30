module

public import BeilinsonSoule.BarJoin

/-!
The signed coproduct of labels used in FINITE-FACES and ONE-SIMPLEX.
There is one term for each choice of a left or right copy of every label.
The right choice carries a minus sign, in addition to the shuffle sign.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Bar.Sides

variable {X Y M P : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup P] [Module ℚ P]

def step (x : X) (F : List X → List X → M) (u v : List X) : M :=
  F (x :: u) v - sign u.length • F u (x :: v)

def both : List X → (List X → List X → M) → M
  | [], F => F [] []
  | x :: t, F => both t (step x F)

theorem both_map (w : List X) (F : List X → List X → M) (L : M →ₗ[ℚ] P) :
    L (both w F) = both w (fun u v => L (F u v)) := by
  induction w generalizing F with
  | nil => rfl
  | cons x w ih =>
    rw [both, ih, both]
    congr 1
    funext u v
    simp [step]

theorem both_sub (w : List X) (F K : List X → List X → M) :
    both w (fun u v => F u v - K u v) = both w F - both w K := by
  induction w generalizing F K with
  | nil => rfl
  | cons x w ih =>
    rw [both, both, both, ← ih]
    congr 1
    funext u v
    simp only [step, smul_sub]
    abel

theorem both_add (w : List X) (F K : List X → List X → M) :
    both w (fun u v => F u v + K u v) = both w F + both w K := by
  induction w generalizing F K with
  | nil => rfl
  | cons x w ih =>
    rw [both, both, both, ← ih]
    congr 1
    funext u v
    simp only [step, smul_add]
    abel

theorem left (w : List X) (F : List X → M) :
    both w (fun u v => if v = [] then F u else 0) = F w := by
  induction w generalizing F with
  | nil => simp [both]
  | cons x w ih =>
    have e : step x (fun u v => if v = [] then F u else 0) =
        (fun u v => if v = [] then F (x::u) else 0) := by
      funext u v
      simp [step]
    rw [both, e]
    exact ih (fun u => F (x::u))

theorem right (w : List X) (F : List X → M) :
    both w (fun u v => if u = [] then F v else 0) = sign w.length • F w := by
  induction w generalizing F with
  | nil => simp [both]
  | cons x w ih =>
    have e : step x (fun u v => if u = [] then F v else 0) =
        (fun u v => if u = [] then -F (x::v) else 0) := by
      funext u v
      cases u <;> simp [step]
    rw [both, e, ih (fun v => -F (x::v))]
    simp

structure Split (w u v : List X) : Prop where
  first : u.Sublist w
  second : v.Sublist w
  size : u.length + v.length = w.length
  disjoint : ∀ a ∈ u, a ∉ v

theorem both_congr {w : List X} (nd : w.Nodup) {F K : List X → List X → M}
    (eq : ∀ u v, Split w u v → F u v = K u v) : both w F = both w K := by
  induction w generalizing F K with
  | nil => exact eq [] [] ⟨.refl _, .refl _, rfl, by simp⟩
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := List.nodup_cons.mp nd
    rw [both, both]
    refine ih hw ?_
    intro u v p
    have hu : x ∉ u := fun h => hx (p.first.subset h)
    have hv : x ∉ v := fun h => hx (p.second.subset h)
    have a : Split (x::w) (x::u) v := by
      refine ⟨.cons_cons _ p.first, .cons _ p.second, ?_, ?_⟩
      · simp [Nat.succ_add, p.size]
      · simp [hv]
        exact p.disjoint
    have b' : Split (x::w) u (x::v) := by
      refine ⟨.cons _ p.first, .cons_cons _ p.second, ?_, ?_⟩
      · simp [← Nat.add_assoc, p.size]
      · intro i hi
        simp only [List.mem_cons, not_or]
        exact ⟨fun h => hu (h ▸ hi), p.disjoint i hi⟩
    rw [step, step, eq _ _ a, eq _ _ b']

theorem both_len (w : List X) (F : List X → List X → Chain Y) (k : ℕ)
    (len : ∀ u v, Len (u.length + v.length + k) (F u v)) :
    Len (w.length + k) (both w F) := by
  induction w generalizing F k with
  | nil => exact len [] []
  | cons x w ih =>
    rw [both, List.length_cons, Nat.add_right_comm, Nat.add_assoc w.length]
    refine ih (step x F) (k+1) ?_
    intro u v
    have a := len (x::u) v
    have b' := len u (x::v)
    simp only [List.length_cons, Nat.succ_add, Nat.add_succ] at a b' ⊢
    exact a.sub (b'.scale _)

def diff (F : List X → List X → M) (u v : List X) : M :=
  extend (fun a => F a v) (faces u) + sign u.length • extend (F u) (faces v)

theorem through (x : X) (F : List X → List X → M) (u v : List X) :
    step x (diff F) u v = -diff (step x F) u v := by
  have a : extend (fun p => step x F p v) (faces u) =
      extend (fun p => F (x::p) v) (faces u) +
        sign u.length • extend (fun p => F p (x::v)) (faces u) := by
    refine (over_faces u).ext _
      ((extend (fun p => F (x::p) v)) + sign u.length • extend (fun p => F p (x::v))) ?_
    intro p hp
    simp [step, ← hp.2, sub_eq_add_neg]
  have b' : extend (step x F u) (faces v) =
      extend (F (x::u)) (faces v) - sign u.length • extend (fun t => F u (x::t)) (faces v) := by
    refine on_words _ ((extend (F (x::u))) - sign u.length • extend (fun t => F u (x::t))) ?_ _
    intro t
    simp [step]
  rw [step, diff, diff, diff, a, b']
  simp only [faces, List.length_cons, sign_next, neg_smul, map_sub, eval, extend_head,
    smul_sub, smul_add, sign_pair]
  abel

theorem closed (w : List X) (F : List X → List X → M) :
    both w (diff F) = 0 := by
  induction w generalizing F with
  | nil => simp [both, diff, faces]
  | cons x w ih =>
    rw [both, show step x (diff F) = (fun u v => -(diff (step x F) u v)) from
      funext fun u => funext (through x F u)]
    have e := both_map w (diff (step x F)) (-(LinearMap.id : M →ₗ[ℚ] M))
    simpa [ih] using e.symm

end BeilinsonSoule.Bar.Sides

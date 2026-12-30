module

public import BeilinsonSoule.WordTests

/-!
The based cone of FREE-PATHS §2. Words record labels. The direction of each
successive edge is forced by the parity of the preceding path. The path
function on the doubled realization is defined on all words. One may restrict
it to either endpoint parity. No invariance under a change of base point is
imposed on this cone.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.PathCone

open WordTests

variable {F V α : Type*} [Field F] [AddCommGroup V] [Module F V]

def erase : List (Option α) → List α
  | [] => []
  | none :: t => erase t
  | some a :: t => a :: erase t

@[simp] theorem erase_some (w : List α) : erase (w.map some) = w := by
  induction w <;> simp [erase, *]

@[simp] theorem erase_append (w v : List (Option α)) :
    erase (w ++ v) = erase w ++ erase v := by
  induction w with
  | nil => rfl
  | cons a t ih => cases a <;> simp [erase, ih]

theorem erase_avoids (a : α) (t : List (Option α)) (h : some a ∉ t) :
    a ∉ erase t := by
  induction t with
  | nil => simp [erase]
  | cons b t ih =>
    cases b <;> simp [erase] at h ⊢
    · exact ih h
    · exact ⟨h.1, ih h.2⟩

/-- All restrictions to a proper subset vanish. -/
def Full {β : Type*} (f : List β → F) : Prop :=
  ∀ (w : List β) (a : β), a ∉ w → f w = 0

def extend (d : α → V →ₗ[F] V) : Option α → V →ₗ[F] V
  | none => LinearMap.id
  | some a => d a

theorem extended (d : α → V →ₗ[F] V) (x : V) (w : List (Option α)) :
    run (extend d) x w = run d x (erase w) := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [erase, run, extend, ih]

/-- Every old edge interchanges two copies, using mutually inverse maps. -/
def edge (a : V ≃ₗ[F] V) : V × V →ₗ[F] V × V :=
  (a.symm.toLinearMap.comp (LinearMap.snd F V V)).prod
    (a.toLinearMap.comp (LinearMap.fst F V V))

@[simp] theorem edge_apply (a : V ≃ₗ[F] V) (x y : V) :
    edge a (x,y) = (a.symm y, a x) := rfl

theorem doubled_involutive (d : α → V ≃ₗ[F] V) (a : Option α) :
    Function.Involutive (extend (fun i => edge (d i)) a) := by
  rintro ⟨x, y⟩
  cases a <;> simp [extend]

theorem cancel {β : Type*} (d : β → V →ₗ[F] V)
    (inv : ∀ a, Function.Involutive (d a)) (x : V) (a : β) (u v : List β) :
    run d x (u ++ a :: a :: v) = run d x (u ++ v) := by
  induction u with
  | nil => exact inv a _
  | cons b u ih => simpa only [List.cons_append, run] using congrArg (d b) ih

/-- The nonzero face is the original function, all exterior faces are zero.
The very same state space suffices when input letters act by involutions. -/
theorem fill (d : α → V →ₗ[F] V) (x : V) (l : V →ₗ[F] F)
    (h : Full (fun w => l (run d x w))) :
    (∀ w : List α, l (run (extend d) x (w.map some)) = l (run d x w)) ∧
    (∀ (w : List (Option α)) (a : α), some a ∉ w → l (run (extend d) x w) = 0) := by
  constructor
  · intro w
    simp [extended]
  · intro w a ha
    rw [extended]
    exact h _ a (erase_avoids a w ha)

omit [Field F] in
/-- For a function invariant under cyclic rotation, erasure still respects
cyclic rotation. This applies to the sum of the two loop readouts. -/
theorem rotate (f : List α → F) (cyc : ∀ a w, f (a :: w) = f (w ++ [a]))
    (a : Option α) (w : List (Option α)) :
    f (erase (a :: w)) = f (erase (w ++ [a])) := by
  cases a <;> simp [erase, cyc]

/-- A nonzero negative rotation rule cannot be preserved by this erasure
on all words when the new label occurs once. -/
theorem defect (f : List α → F) (w : List α) :
    f (erase (none :: w.map some)) + f (erase (w.map some ++ [none])) =
      2 * f w := by simp [erase, two_mul]

end BeilinsonSoule.PathCone

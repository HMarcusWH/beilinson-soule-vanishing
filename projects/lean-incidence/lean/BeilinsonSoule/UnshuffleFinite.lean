module

public import BeilinsonSoule.Unshuffle

/-!
A finite realization of every mixed operation. A state reads two partial
matrix products in their given order and remembers the parity of the second.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Unshuffle

open WordTests Module
universe u

variable {F : Type u} [Field F] {α β : Type*}

def FiniteWord (f : List α → F) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module F V) (_ : FiniteDimensional F V)
    (d : α → End F V) (x : V) (e : V →ₗ[F] F), ∀ w, f w = e (run d x w)

variable {V : Type u} [AddCommGroup V] [Module F V]

abbrev Form (F V : Type u) [Field F] [AddCommGroup V] [Module F V] :=
  End F V →ₗ[F] End F V →ₗ[F] F

abbrev State (F V : Type u) [Field F] [AddCommGroup V] [Module F V] :=
  Bool → Form F V

def init (e : V →ₗ[F] F) (x : V) : State F V := fun _ =>
  { toFun := fun A => {
      toFun := fun B => e (A (B x))
      map_add' := by intros; simp
      map_smul' := by intros; simp }
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }

def read : State F V →ₗ[F] F where
  toFun := fun g => g false 1 1
  map_add' := by intros; simp
  map_smul' := by intros; simp

def post (d : End F V) : End F (End F V) where
  toFun A := A * d
  map_add' := by intros; exact add_mul _ _ _
  map_smul' := by intros; ext; simp

def alt (F : Type*) [Field F] (p : Bool) : F := if p then -1 else 1

variable (c : Scale F)

def step2 (d : End F V) (m : Bool) : End F (State F V) where
  toFun g p :=
    if m then (c.k * alt F p) • ((g (!p)).compl₁₂ (post d) (post d))
    else c.s • (alt F p • ((g p).compl₁₂ (post d) LinearMap.id) +
      (g (!p)).compl₁₂ LinearMap.id (post d))
  map_add' := by
    intro g h
    funext p
    ext A B
    cases m <;> simp [mul_add]
    ring
  map_smul' := by
    intro a g
    funext p
    ext A B
    cases m <;> simp <;> ring

def mat (d : α → End F V) : List α → End F V
  | [] => 1
  | a :: w => d a * mat d w

theorem matApp (d : α → End F V) (u v : List α) :
    mat d (u ++ v) = mat d u * mat d v := by
  induction u <;> simp [mat, *, mul_assoc]

theorem matRun (d : α → End F V) (x : V) (u : List α) :
    mat d u x = run d x u := by
  induction u <;> simp [mat, run, *]

def bit (w : List α) := decide (w.length % 2 = 1)

theorem bitPush (v : List α) (a : α) : bit (v ++ [a]) = !bit v := by
  by_cases hw : v.length % 2 = 1
  · have h : (v.length + 1) % 2 ≠ 1 := by omega
    simp [bit, hw, h]
  · have h : (v.length + 1) % 2 = 1 := by omega
    simp [bit, hw, h]

theorem altBit (v : List α) : alt F (bit v) = sign F v := by
  induction v with
  | nil => simp [alt, bit]
  | cons a t ih =>
    have e : bit (a :: t) = !bit t := by
      rw [← bitPush t a]
      simp [bit]
    rw [sign_cons, ← ih, e]
    cases bit t <;> simp [alt]

variable (l : β → α) (b : β → Bool)

theorem machine (d : α → End F V) (e : V →ₗ[F] F) (x : V)
    (w : List β) (u v : List α) :
    run (fun i => step2 c (d (l i)) (b i)) (init e x) w (bit v) (mat d u) (mat d v) =
    walk c l b (base (fun t => e (run d x t))) w u v := by
  induction w generalizing u v with
  | nil => simp [run, walk, base, init, ← matRun, matApp]
  | cons a w ih =>
    have P := ih (u ++ [l a]) v
    have Q := ih u (v ++ [l a])
    have Z := ih (u ++ [l a]) (v ++ [l a])
    simp only [bitPush, matApp, mat, mul_one] at P Q Z
    rw [walk]
    cases h : b a <;> simp only [act, Bool.false_eq_true, ite_false, ite_true, ← P, ← Q, ← Z]
    all_goals simp [run, step2, post, h, altBit, mul_add]

theorem finite {f : List α → F} (h : FiniteWord f) : FiniteWord (out c l b f) := by
  obtain ⟨V, g, m, fd, d, x, e, hf⟩ := h
  refine ⟨State F V, inferInstance, inferInstance, inferInstance, (fun i =>
    step2 c (d (l i)) (b i)), init e x, read, ?_⟩
  intro w
  rw [show f = (fun t => e (run d x t)) from funext hf]
  exact (machine c l b d e x w [] []).symm

end BeilinsonSoule.Unshuffle

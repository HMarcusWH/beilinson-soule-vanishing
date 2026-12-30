module

public import BeilinsonSoule.BarSubdivision

/-!
Comparison to the identity, with equivariance and control of degeneracies.
-/

@[expose] public section

noncomputable section

namespace BeilinsonSoule.Bar.Colors

variable {X : Type*} [DecidableEq X] (P : Colors (Finset X) X) (cols : List ℕ)

def hom : ℕ → List X → Chain X
  | 0 => fun _ => 0
  | n+1 => fun w => match w with
    | [] => 0
    | x::v => head x (b (x::v) - P.proj cols (n+1) (x::v) - extend (hom n) (faces (x::v)))

theorem hom_step (n : ℕ) (x : X) (v : List X) :
    P.hom cols (n+1) (x::v) =
      head x (b (x::v) - P.proj cols (n+1) (x::v) - extend (P.hom cols n) (faces (x::v))) := rfl

theorem hom_d {n : ℕ} {w : List X} (len : w.length = n) (h : P.Allowed cols w) :
    d (P.hom cols n w) = b w - P.proj cols n w - extend (P.hom cols (n-1)) (faces w) := by
  induction n generalizing w with
  | zero =>
    have e := List.length_eq_zero_iff.mp len
    subst w
    simp [hom, proj, bary, pack_empty, faces]
  | succ n ih =>
    have prev : d (extend (P.hom cols n) (faces w)) =
        faces w - extend (P.proj cols n) (faces w) := by
      let L := (LinearMap.id : Chain X →ₗ[ℚ] Chain X) - extend (P.proj cols n) -
        (extend (P.hom cols (n-1))).comp d
      have e : d (extend (P.hom cols n) (faces w)) = L (faces w) := by
        refine (over_faces w).ext (d.comp (extend (P.hom cols n))) L ?_
        intro u hu
        simp only [L, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, eval, d_b]
        exact ih (by omega) (h.sub hu.1)
      rw [e]
      simp [L, d_faces]
    cases w with
    | nil => simp at len
    | cons x v =>
      rw [hom_step, d_head, map_sub d, map_sub d, d_b, proj_d _ _ len h, prev, sub_self, map_zero,
        sub_zero, Nat.succ_sub_one]

theorem hom_len {n : ℕ} {w : List X} (len : w.length = n) (h : P.Allowed cols w) :
    Len (n+1) (P.hom cols n w) := by
  induction n generalizing w with
  | zero => rw [hom]; exact over_zero
  | succ n ih =>
    cases w with
    | nil => simp at len
    | cons x v =>
      rw [hom]
      apply head_len
      refine ((over_b (P := fun u : List X => u.length = n+1) len).sub
        (P.proj_len cols len h)).sub ?_
      refine (over_faces _).bind (extend (P.hom cols n)) ?_
      intro u hu
      rw [eval]
      exact ih (by omega) (h.sub hu.1)

theorem hom_map {a : X → X} (nat : P.Natural (Finset.image a) a)
    {n : ℕ} {w : List X} (len : w.length = n) (h : P.Allowed cols w) :
    P.hom cols n (w.map a) = push a (P.hom cols n w) := by
  induction n generalizing w with
  | zero => simp [hom]
  | succ n ih =>
    have comp : extend (P.hom cols n) (faces (w.map a)) =
        push a (extend (P.hom cols n) (faces w)) := by
      rw [← push_faces, extend_push]
      symm
      refine over_compare (over_faces _) _ _ _ ?_
      intro u hu
      exact (ih (by omega) (h.sub hu.1)).symm
    cases w with
    | nil => simp at len
    | cons x v =>
      rw [List.map_cons, hom_step, hom_step, push_head, map_sub (push a), map_sub (push a), push_b,
          ← List.map_cons, proj_map _ _ nat len h, comp]

theorem hom_deg {n : ℕ} {w : List X} (len : w.length = n) (deg : Degenerate w) :
    Over Degenerate (P.hom cols n w) := by
  induction n generalizing w with
  | zero => rw [hom]; exact over_zero
  | succ n ih =>
    have old : Over Degenerate (extend (P.hom cols n) (faces w)) := by
      have both : Over (fun u => u.length = n ∧ Degenerate u) (faces w) := by
        intro u hu
        have := (over_faces w u hu).2
        exact ⟨by omega, deg_faces deg u hu⟩
      refine both.bind (extend (P.hom cols n)) ?_
      intro u hu
      rw [eval]
      exact ih hu.1 hu.2
    cases w with
    | nil => simp at len
    | cons x v =>
      rw [hom_step, proj_deg _ _ len deg, sub_zero]
      exact deg_head ((over_b deg).sub old) x

end BeilinsonSoule.Bar.Colors

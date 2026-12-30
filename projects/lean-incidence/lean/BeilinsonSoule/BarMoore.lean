module

public import BeilinsonSoule.BarWreath

/-! A Moore representative for a normalized homogeneous group cycle.
This construction introduces only degenerate words. It commutes with
every change of vertex labels. -/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Bar.Moore

open Classical

variable {X Y G : Type*}

def m : ℕ → List X → Chain X
  | 0, _ => b []
  | _+1, [] => 0
  | n+1, x::t => head x (extend (m n) (faces (x::t)))

def dropAt (i : ℕ) : Chain X →ₗ[ℚ] Chain X := extend fun t => b (t.eraseIdx i)

@[simp] theorem drop_b (i : ℕ) (u : List X) :
    dropAt i (b u) = b (u.eraseIdx i) := eval _ _

theorem drop_first (x : X) (z : Chain X) : dropAt 0 (head x z) = z := by
  refine on_words ((dropAt 0).comp (head x)) LinearMap.id ?_ z
  intro u
  simp

theorem drop_next (i : ℕ) (x : X) (z : Chain X) :
    dropAt (i+1) (head x z) = head x (dropAt i z) := by
  refine on_words ((dropAt (i+1)).comp (head x)) ((head x).comp (dropAt i)) ?_ z
  intro u
  simp

theorem m_len {w : List X} {n : ℕ} (e : w.length = n) : Len n (m n w) := by
  induction n generalizing w with
  | zero => rw [m]; exact over_b rfl
  | succ n ih =>
    cases w with
    | nil => simp at e
    | cons x w =>
      rw [m]
      apply head_len
      refine (over_faces (x::w)).bind (extend (m n)) ?_
      intro u hu
      rw [eval]
      exact ih (by omega)

theorem m_deg {w : List X} {n : ℕ} (e : w.length = n) (deg : Degenerate w) : m n w = 0 := by
  induction n generalizing w with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp e
    cases deg
  | succ n ih =>
    cases w with
    | nil => simp at e
    | cons x w =>
      have h : Over (fun u => u.length = n ∧ Degenerate u) (faces (x::w)) := by
        intro u hu
        have := (over_faces _ u hu).2
        exact ⟨by omega, deg_faces deg u hu⟩
      rw [m, over_vanish h _ (fun u p => ih p.1 p.2), map_zero]

theorem m_error {w : List X} {n : ℕ} (e : w.length = n) :
    Over Degenerate (m n w - b w) := by
  induction n generalizing w with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp e
    rw [m, sub_self]
    exact over_zero
  | succ n ih =>
    cases w with
    | nil => simp at e
    | cons x w =>
      rw [m, faces, map_sub, eval, map_sub, sub_right_comm, ← head_b, ← map_sub]
      apply Over.sub (deg_head (ih (Nat.succ.inj e)) x)
      rw [extend_head]
      refine (over_faces w).bind ((head x).comp (extend (fun u => m n (x::u)))) ?_
      intro u hu
      rw [LinearMap.comp_apply, eval]
      cases n with
      | zero =>
        have l : w.length = 0 := Nat.succ.inj e
        have q := hu.2
        omega
      | succ k =>
        rw [m]
        refine (over_all _).bind ((head x).comp (head x)) ?_
        intro r _
        simp only [LinearMap.comp_apply, head_b]
        exact over_b (.double x r)

theorem m_map (f : X → Y) {w : List X} {n : ℕ} (e : w.length = n) :
    m n (w.map f) = push f (m n w) := by
  induction n generalizing w with
  | zero => simp [m]
  | succ n ih =>
    cases w with
    | nil => simp at e
    | cons x w =>
      rw [List.map_cons, m, m, push_head, ← List.map_cons, ← push_faces, extend_push]
      congr 1
      symm
      refine over_compare (over_faces _) _ _ _ ?_
      intro t ht
      exact (ih (show t.length = n by omega)).symm

theorem first {w : List X} {n : ℕ} (e : w.length = n+1) :
    dropAt 0 (m (n+1) w) = extend (m n) (faces w) := by
  cases w with
  | nil => simp at e
  | cons x w => rw [m, drop_first]

theorem other {w : List X} {n i : ℕ} (e : w.length = n+1) (lt : i < n) :
    dropAt (i+1) (m (n+1) w) = 0 := by
  induction n generalizing w i with
  | zero => omega
  | succ n ih =>
    cases w with
    | nil => simp at e
    | cons x w =>
      rw [m, drop_next]
      suffices h : dropAt i (extend (m (n+1)) (faces (x::w))) = 0 by rw [h,map_zero]
      cases i with
      | zero =>
        have a : dropAt 0 (extend (m (n+1)) (faces (x::w))) =
            extend (m n) (d (faces (x::w))) := by
          refine (over_faces _).ext ((dropAt 0).comp (extend (m (n+1))))
            ((extend (m n)).comp d) ?_
          intro t ht
          rw [LinearMap.comp_apply, LinearMap.comp_apply, eval, d_b]
          exact first (by omega)
        rw [a, d_faces, map_zero]
      | succ i =>
        refine (over_faces _).ext ((dropAt (i+1)).comp (extend (m (n+1)))) 0 ?_
        intro t ht
        rw [LinearMap.comp_apply, eval, LinearMap.zero_apply]
        exact ih (by omega) (by omega)

variable [Group G]

theorem normal_m {w : List G} {n : ℕ} (e : w.length = n) :
    coin (m n w) = coin (extend (m n) (norm (b w))) := by
  rw [norm_b]
  split
  · next h => rw [m_deg e h, map_zero, map_zero, map_zero]
  · rw [eval]
    cases w with
    | nil => rfl
    | cons x w =>
      rw [canon, m_map _ e]
      exact (coin_trans _ _).symm

/-- All deletions vanish separately before passing to the normalized
quotient, and the original normalized representative is unchanged. -/
theorem balanced {n : ℕ} {z : Chain G} (cy : Cycle (n+1) z) :
    ∃ a : Chain G, Len (n+1) a ∧ norm a = norm z ∧
      ∀ i < n+1, coin (dropAt i a) = 0 := by
  refine ⟨extend (m (n+1)) z, ?_, ?_, ?_⟩
  · refine cy.1.bind _ ?_
    intro w hw
    rw [eval]
    exact m_len hw
  · refine cy.1.ext (norm.comp (extend (m (n+1)))) norm ?_
    intro w hw
    rw [LinearMap.comp_apply, eval, ← sub_eq_zero, ← map_sub]
    exact norm_deg (m_error hw)
  · intro i hi
    cases i with
    | zero =>
      have e : dropAt 0 (extend (m (n+1)) z) = extend (m n) (d z) := by
        refine cy.1.ext ((dropAt 0).comp (extend (m (n+1)))) ((extend (m n)).comp d) ?_
        intro w hw
        rw [LinearMap.comp_apply, LinearMap.comp_apply, eval, d_b]
        exact first hw
      have l : Len n (d z) := by
        refine cy.1.bind d ?_
        intro w hw
        rw [d_b]
        exact (over_faces w).weaken fun u hu => by omega
      have a : coin (extend (m n) (d z)) = coin (extend (m n) (norm (d z))) := by
        refine l.ext (coin.comp (extend (m n))) ((coin.comp (extend (m n))).comp norm) ?_
        intro w hw
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, eval]
        exact normal_m hw
      rw [e, a, cy.2, map_zero, map_zero]
    | succ i =>
      have a : dropAt (i+1) (extend (m (n+1)) z) = (0 : Chain G →ₗ[ℚ] Chain G) z := by
        refine cy.1.ext ((dropAt (i+1)).comp (extend (m (n+1)))) 0 ?_
        intro w hw
        rw [LinearMap.comp_apply, eval, LinearMap.zero_apply]
        exact other hw (by omega)
      rw [a, LinearMap.zero_apply, map_zero]

end BeilinsonSoule.Bar.Moore

module

public import BeilinsonSoule.BarJoin

/-!
Stable partition of a word into two blocks. The sign counts the inversions
between blocks. Deletion need not preserve that sign.
-/

@[expose] public section

noncomputable section

namespace BeilinsonSoule.Bar

variable {X Y : Type*}

def left (p : X → Bool) (w : List X) := w.filter p

def right (p : X → Bool) (w : List X) := w.filter (fun x => !p x)

def shuffle (p : X → Bool) : List X → ℚ
  | [] => 1
  | x::w => if p x then shuffle p w else shuffle p w * sign (left p w).length

theorem lengths (p : X → Bool) (w : List X) :
    (left p w).length + (right p w).length = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    unfold left right at *
    cases h : p x <;> simp [h] <;> omega

theorem left_true {p : X → Bool} {x : X} (h : p x = true) (w : List X) :
    left p (x::w) = x :: left p w := by simp [left, h]

theorem right_true {p : X → Bool} {x : X} (h : p x = true) (w : List X) :
    right p (x::w) = right p w := by simp [right, h]

theorem left_false {p : X → Bool} {x : X} (h : p x = false) (w : List X) :
    left p (x::w) = left p w := by simp [left, h]

theorem right_false {p : X → Bool} {x : X} (h : p x = false) (w : List X) :
    right p (x::w) = x :: right p w := by simp [right, h]

def splitMap (p : X → Bool) (F G : List X → Chain Y) (w : List X) :=
  shuffle p w • join (F (left p w)) (G (right p w))

def twist (F : List X → Chain Y) (a : List X) := sign a.length • F a

theorem twist_faces (F : List X → Chain Y) (w : List X) :
    extend (twist F) (faces w) = -(sign w.length • extend F (faces w)) := by
  suffices e : extend (twist F) (faces w) = ((-sign w.length) • extend F) (faces w) by
    simpa using e
  refine (over_faces w).ext _ _ ?_
  intro v hv
  rw [LinearMap.smul_apply, eval, eval, twist, ← hv.2, sign_next, neg_neg]

theorem split_cons_left {p : X → Bool} {x : X} (h : p x = true)
    (F G : List X → Chain Y) :
    (fun w => splitMap p F G (x::w)) = splitMap p (fun a => F (x::a)) G := by
  funext w
  simp [splitMap, shuffle, h, left_true h, right_true h]

theorem split_cons_right {p : X → Bool} {x : X} (h : p x = false)
    (F G : List X → Chain Y) :
    (fun w => splitMap p F G (x::w)) = splitMap p (twist F) (fun a => G (x::a)) := by
  funext w
  simp [splitMap, shuffle, h, left_false h, right_false h, twist, map_smul, mul_smul]

theorem split_faces (p : X → Bool) (F G : List X → Chain Y) (w : List X) :
    extend (splitMap p F G) (faces w) = shuffle p w •
      (join (extend F (faces (left p w))) (G (right p w)) +
        sign (left p w).length • join (F (left p w)) (extend G (faces (right p w)))) := by
  induction w generalizing F G with
  | nil => simp [faces, left, right]
  | cons x w ih =>
    rw [faces, map_sub, eval, extend_head]
    cases h : p x with
    | true =>
      rw [split_cons_left h, ih, left_true h, right_true h, shuffle, ite_eq_left h,
          faces, map_sub, eval, extend_head, map_sub, LinearMap.sub_apply,
          List.length_cons, sign_next, neg_smul]
      unfold splitMap
      rw [← smul_sub]
      congr 1
      abel
    | false =>
      rw [split_cons_right h, ih, left_false h, right_false h, shuffle,
          ite_eq_right (by simp [h]), twist_faces, twist, faces, map_sub, eval,
          extend_head, map_sub, map_neg, map_smul, map_smul, LinearMap.neg_apply,
          LinearMap.smul_apply, LinearMap.smul_apply, sign_pair, mul_smul]
      unfold splitMap
      rw [← smul_sub]
      congr 1
      simp only [smul_add, smul_sub, sign_pair]
      abel

theorem split_chain (p : X → Bool) (F G : List X → Chain Y) (w : List X)
    (len : Len (left p w).length (F (left p w)))
    (f : d (F (left p w)) = extend F (faces (left p w)))
    (g : d (G (right p w)) = extend G (faces (right p w))) :
    d (splitMap p F G w) = extend (splitMap p F G) (faces w) := by
  rw [split_faces, splitMap, map_smul, d_join len, f, g]

theorem split_len (p : X → Bool) (F G : List X → Chain Y) (w : List X)
    (f : Len (left p w).length (F (left p w))) (g : Len (right p w).length (G (right p w))) :
    Len w.length (splitMap p F G w) := by
  have a := (join_len f g).scale (shuffle p w)
  rw [lengths] at a
  exact a

theorem parts_map {p : X → Bool} {a : X → X} {w : List X}
    (h : ∀ x ∈ w, p (a x) = p x) :
    left p (w.map a) = (left p w).map a ∧ right p (w.map a) = (right p w).map a ∧
      shuffle p (w.map a) = shuffle p w := by
  induction w with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x w ih =>
    obtain ⟨l,r,s⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    cases e : p x with
    | true =>
      have t := hx.trans e
      simp only [List.map_cons, left_true e, right_true e, left_true t, right_true t,
        l, r, shuffle, e, t, s, ite_true, and_self]
    | false =>
      have t := hx.trans e
      simp [left_false e, right_false e, left_false t, right_false t, l, r, shuffle, e, t, s]

theorem split_map (p : X → Bool) (F G : List X → Chain Y) {a : X → X} {w : List X}
    (A : Y → Y) (h : ∀ x ∈ w, p (a x) = p x)
    (f : F ((left p w).map a) = push A (F (left p w)))
    (g : G ((right p w).map a) = push A (G (right p w))) :
    splitMap p F G (w.map a) = push A (splitMap p F G w) := by
  obtain ⟨l,r,s⟩ := parts_map h
  rw [splitMap, splitMap, l, r, s, f, g, map_smul, push_join]

end BeilinsonSoule.Bar

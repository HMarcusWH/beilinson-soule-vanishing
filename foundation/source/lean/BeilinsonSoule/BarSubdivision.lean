module

public import BeilinsonSoule.BarColors

/-!
Barycentric lists using the entire underlying set, including when a vertex is
repeated. The upper argument of the recursion is the length of the input word.
-/

@[expose] public section

noncomputable section

namespace BeilinsonSoule.Bar

open Finset

variable {X Y Z : Type*}

theorem extend_push (F : List Y → Chain Z) (f : X → Y) (v : Chain X) :
    extend F (push f v) = extend (fun w => F (w.map f)) v := by
  apply on_words ((extend F).comp (push f)) (extend (fun w => F (w.map f))) _ v
  intro w
  simp

theorem over_vanish {p : List X → Prop} {v : Chain X} (h : Over p v)
    (F : List X → Chain Y) (e : ∀ w, p w → F w = 0) : extend F v = 0 := by
  suffices q : extend F v = (0 : Chain X →ₗ[ℚ] Chain Y) v by simpa using q
  refine h.ext _ _ ?_
  intro w hw
  rw [eval, e w hw, LinearMap.zero_apply]

theorem over_compare {p : List X → Prop} {v : Chain X} (h : Over p v)
    (L : Chain Y →ₗ[ℚ] Chain Z) (F : List X → Chain Y) (G : List X → Chain Z)
    (e : ∀ w, p w → L (F w) = G w) : L (extend F v) = extend G v := by
  refine h.ext (L.comp (extend F)) (extend G) ?_
  intro w hw
  rw [LinearMap.comp_apply, eval, eval, e w hw]

inductive Degenerate : List X → Prop where
  | double (x : X) (w : List X) : Degenerate (x::x::w)
  | cons (x : X) {w : List X} : Degenerate w → Degenerate (x::w)

theorem deg_head {z : Chain X} (h : Over Degenerate z) (x : X) :
    Over Degenerate (head x z) := by
  refine h.bind (head x) ?_
  intro w hw
  rw [head_b]
  exact over_b (hw.cons x)

theorem deg_faces {w : List X} (h : Degenerate w) : Over Degenerate (faces w) := by
  induction h with
  | double x w =>
    rw [faces, faces, map_sub, head_b, sub_sub_cancel]
    refine (over_all (faces w)).bind ((head x).comp (head x)) ?_
    intro u _
    rw [LinearMap.comp_apply, head_b, head_b]
    exact over_b (.double x u)
  | cons x h ih =>
    rw [faces]
    exact (over_b h).sub (deg_head ih x)

variable [DecidableEq X]

def bary : ℕ → List X → Chain (Finset X)
  | 0 => fun _ => b []
  | n+1 => fun w => head w.toFinset (extend (bary n) (faces w))

theorem bary_d {n : ℕ} {w : List X} (len : w.length = n+1) :
    d (bary (n+1) w) = extend (bary n) (faces w) := by
  rw [bary, d_head]
  suffices e : d (extend (bary n) (faces w)) = 0 by rw [e, map_zero, sub_zero]
  induction n generalizing w with
  | zero =>
    trans extend (fun _ : List X => (0 : Chain (Finset X))) (faces w)
    · apply over_compare (over_faces w)
      intro u _
      simp [bary, faces]
    · exact over_vanish (over_faces w) _ (fun _ _ => rfl)
  | succ n ih =>
    have prev : ∀ u : List X, u.length = n+1 →
        d (bary (n+1) u) = extend (bary n) (faces u) := by
      intro u hu
      rw [bary, d_head, ih hu, map_zero, sub_zero]
    have e : d (extend (bary (n+1)) (faces w)) = extend (bary n) (d (faces w)) := by
      refine (over_faces w).ext (d.comp (extend (bary (n+1)))) ((extend (bary n)).comp d) ?_
      intro u hu
      rw [LinearMap.comp_apply, LinearMap.comp_apply, eval, d_b, prev u (by omega)]
    rw [e, d_faces, map_zero]

theorem bary_map [DecidableEq Y] (f : X → Y) {n : ℕ} {w : List X} (len : w.length = n) :
    bary n (w.map f) = push (Finset.image f) (bary n w) := by
  induction n generalizing w with
  | zero => simp [bary]
  | succ n ih =>
    have e : (w.map f).toFinset = Finset.image f w.toFinset := by
      ext y
      simp
    rw [bary, bary, push_head]
    dsimp only
    rw [e, ← push_faces, extend_push]
    congr 1
    symm
    refine over_compare (over_faces w) _ _ _ ?_
    intro u hu
    exact (ih (show u.length = n by omega)).symm

theorem bary_deg {n : ℕ} {w : List X} (len : w.length = n) (deg : Degenerate w) :
    bary n w = 0 := by
  induction n generalizing w with
  | zero =>
    have e := List.length_eq_zero_iff.mp len
    subst w
    cases deg
  | succ n ih =>
    rw [bary]
    have l := over_faces w
    have q := deg_faces deg
    have both : Over (fun u => u.length = n ∧ Degenerate u) (faces w) := by
      intro u hu
      have := (l u hu).2
      exact ⟨by omega, q u hu⟩
    dsimp only
    rw [over_vanish both (bary n) (fun u h => ih h.1 h.2), map_zero]

def Nested (l : List (Finset X)) (U : Finset X) :=
  (∀ F ∈ l, F.Nonempty ∧ F ⊆ U) ∧ ∀ F ∈ l, ∀ H ∈ l, F ⊆ H ∨ H ⊆ F

omit [DecidableEq X] in
theorem nested_head {l : List (Finset X)} {U V : Finset X} (h : Nested l U) (s : U ⊆ V)
    (ne : V.Nonempty) : Nested (V::l) V := by
  constructor
  · intro F hF
    rcases List.mem_cons.mp hF with rfl | m
    · exact ⟨ne, Subset.rfl⟩
    · exact ⟨(h.1 F m).1, (h.1 F m).2.trans s⟩
  · intro F hF H hH
    rcases List.mem_cons.mp hF with rfl | f <;> rcases List.mem_cons.mp hH with rfl | g
    · exact Or.inl Subset.rfl
    · exact Or.inr ((h.1 _ g).2.trans s)
    · exact Or.inl ((h.1 _ f).2.trans s)
    · exact h.2 _ f _ g

theorem smaller {w u : List X} (h : u.Sublist w) : u.toFinset ⊆ w.toFinset :=
  fun _ e => List.mem_toFinset.mpr (h.subset (List.mem_toFinset.mp e))

theorem bary_nested {n : ℕ} {w : List X} (len : w.length = n) :
    Over (fun l => l.length = n ∧ Nested l w.toFinset) (bary n w) := by
  induction n generalizing w with
  | zero =>
    rw [bary]
    exact over_b ⟨rfl, by simp [Nested]⟩
  | succ n ih =>
    have ne : w.toFinset.Nonempty := by
      cases w with
      | nil => simp at len
      | cons x v => exact ⟨x, List.mem_toFinset.mpr List.mem_cons_self⟩
    rw [bary]
    refine (over_faces w).bind ((head w.toFinset).comp (extend (bary n))) ?_
    intro u hu
    rw [LinearMap.comp_apply, eval]
    refine (ih (show u.length = n by omega)).bind (head w.toFinset) ?_
    intro l hl
    rw [head_b]
    exact over_b ⟨congrArg (· + 1) hl.1, nested_head hl.2 (smaller hu.1) ne⟩

namespace Colors

variable (P : Colors (Finset X) X) (cols : List ℕ)

/-- Admissibility is inherited by every subword. -/
def Allowed (w : List X) :=
  ∀ l, Nested l w.toFinset → P.Fits l cols

variable {P cols}

theorem Allowed.sub {u w : List X} (h : P.Allowed cols w) (a : u.Sublist w) :
    P.Allowed cols u := by
  intro l r
  exact h l ⟨fun F f => ⟨(r.1 F f).1, (r.1 F f).2.trans (smaller a)⟩, r.2⟩

variable (P cols)

def proj (n : ℕ) (w : List X) := extend (P.pack cols) (bary n w)

theorem proj_zero {n : ℕ} {w : List X} (len : w.length = n) (h : P.Allowed cols w)
    (short : P.slots cols < n) : P.proj cols n w = 0 := by
  apply over_vanish (bary_nested len)
  intro l hl
  exact (P.pack_ok (h l hl.2)).2.2 (by omega)

theorem proj_len {n : ℕ} {w : List X} (len : w.length = n) (h : P.Allowed cols w) :
    Len n (P.proj cols n w) := by
  refine (bary_nested len).bind (extend (P.pack cols)) ?_
  intro l hl
  rw [eval, ← hl.1]
  exact (P.pack_ok (h l hl.2)).1

theorem proj_d {n : ℕ} {w : List X} (len : w.length = n+1) (h : P.Allowed cols w) :
    d (P.proj cols (n+1) w) = extend (P.proj cols n) (faces w) := by
  have e : d (P.proj cols (n+1) w) = extend (P.pack cols) (d (bary (n+1) w)) := by
    refine (bary_nested len).ext (d.comp (extend (P.pack cols))) ((extend (P.pack cols)).comp d) ?_
    intro l hl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, eval, d_b]
    exact (P.pack_ok (h l hl.2)).2.1
  rw [e, bary_d len]
  exact over_compare (over_faces w) _ _ _ (fun _ _ => rfl)

theorem proj_map {a : X → X} (nat : P.Natural (Finset.image a) a)
    {n : ℕ} {w : List X} (len : w.length = n) (h : P.Allowed cols w) :
    P.proj cols n (w.map a) = push a (P.proj cols n w) := by
  rw [proj, proj, bary_map a len, extend_push]
  symm
  exact over_compare (bary_nested len) _ _ _
    (fun l hl => (P.pack_map nat (h l hl.2)).symm)

theorem proj_deg {n : ℕ} {w : List X} (len : w.length = n) (deg : Degenerate w) :
    P.proj cols n w = 0 := by rw [proj, bary_deg len deg, map_zero]

end Colors
end BeilinsonSoule.Bar

module

public import BeilinsonSoule.BarSplit

/-!
Coloring data on a family of compatible letters. A block can use at most
two places. A block of capacity one has identically zero edge chain.
-/

@[expose] public section

noncomputable section

namespace BeilinsonSoule.Bar

structure Colors (X Y : Type*) where
  good : X → Prop
  rel : X → X → Prop
  color : X → ℕ
  cap : ℕ → ℕ
  pos : ∀ i, 0 < cap i
  vertex : X → Chain Y
  edge : X → X → Chain Y
  length1 : ∀ x, good x → Len 1 (vertex x)
  length2 : ∀ x y, good x → good y → rel x y → color x = color y → Len 2 (edge x y)
  aug : ∀ x, good x → d (vertex x) = b []
  diff : ∀ x y, good x → good y → rel x y → color x = color y →
    d (edge x y) = vertex y - vertex x
  add : ∀ x y z, good x → good y → good z → rel x y → rel y z → rel x z →
    color x = color y → color y = color z → edge x y + edge y z = edge x z
  short : ∀ x y, good x → good y → rel x y → color x = color y →
    cap (color x) < 2 → edge x y = 0

namespace Colors

variable {X Y : Type*} (P : Colors X Y)

def Fits (w : List X) (cols : List ℕ) :=
  (∀ x ∈ w, P.good x ∧ P.color x ∈ cols) ∧ ∀ x ∈ w, ∀ y ∈ w, P.rel x y

structure Natural (a : X → X) (A : Y → Y) : Prop where
  color : ∀ x, P.good x → P.color (a x) = P.color x
  vertex : ∀ x, P.good x → P.vertex (a x) = push A (P.vertex x)
  edge : ∀ x y, P.good x → P.good y → P.rel x y → P.color x = P.color y →
    P.edge (a x) (a y) = push A (P.edge x y)

def block : List X → Chain Y
  | [] => b []
  | [x] => P.vertex x
  | [x,y] => P.edge x y
  | _::_::_::_ => 0

theorem block_ok {w : List X} {c : ℕ} (h : P.Fits w [c]) :
    Len w.length (P.block w) ∧
    d (P.block w) = extend P.block (faces w) ∧
    (P.cap c < w.length → P.block w = 0) := by
  have g : ∀ x ∈ w, P.good x := fun x hx => (h.1 x hx).1
  have k : ∀ x ∈ w, P.color x = c := fun x hx =>
    List.mem_singleton.mp (h.1 x hx).2
  obtain _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u,w⟩⟩⟩⟩ := w
  · exact ⟨over_b rfl, by simp [block, faces], fun e => (Nat.not_lt_zero _ e).elim⟩
  · have a := g x (by simp)
    exact ⟨P.length1 x a, by simp [block, faces, P.aug x a],
      fun e => (Nat.not_lt_of_le (P.pos c) e).elim⟩
  · have a := g x (by simp)
    have b' := g y (by simp)
    have r := h.2 x (by simp) y (by simp)
    have h1 := k x (by simp)
    have e := h1.trans (k y (by simp)).symm
    refine ⟨P.length2 x y a b' r e, ?_, ?_⟩
    · simp [block, faces, P.diff x y a b' r e]
    · intro t
      exact P.short x y a b' r e (h1.symm ▸ (show P.cap c < 2 from t))
  · have a := P.add x y z (g _ (by simp)) (g _ (by simp)) (g _ (by simp))
      (h.2 _ (by simp) _ (by simp)) (h.2 _ (by simp) _ (by simp)) (h.2 _ (by simp) _ (by simp))
      ((k _ (by simp)).trans (k _ (by simp)).symm) ((k _ (by simp)).trans (k _ (by simp)).symm)
    refine ⟨over_zero, ?_, fun _ => rfl⟩
    simp [block, faces, ← a]
  · refine ⟨over_zero, ?_, fun _ => rfl⟩
    rw [block, map_zero]
    symm
    suffices h : extend P.block (faces (x::y::z::u::w)) =
        (0 : Chain X →ₗ[ℚ] Chain Y) (faces (x::y::z::u::w)) by simpa using h
    refine (over_faces _).ext _ _ ?_
    intro l hl
    have e := hl.2
    simp only [List.length_cons] at e
    rw [eval, LinearMap.zero_apply]
    obtain _ | ⟨a, _ | ⟨b, _ | ⟨c,l⟩⟩⟩ := l <;>
      first | rfl | simp only [List.length_cons, List.length_nil] at e; omega

theorem block_map {a : X → X} {A : Y → Y} (nat : P.Natural a A)
    {w : List X} {c : ℕ} (h : P.Fits w [c]) :
    P.block (w.map a) = push A (P.block w) := by
  obtain _ | ⟨x, _ | ⟨y, _ | ⟨z,w⟩⟩⟩ := w
  · simp [block]
  · exact nat.vertex x (h.1 x (by simp)).1
  · obtain ⟨g, e⟩ := h.1 x (by simp)
    obtain ⟨g', e'⟩ := h.1 y (by simp)
    exact nat.edge x y g g' (h.2 _ (by simp) _ (by simp))
      ((List.mem_singleton.mp e).trans (List.mem_singleton.mp e').symm)
  · exact (map_zero _).symm

def pick (c : ℕ) (x : X) := decide (P.color x = c)

theorem parts {c : ℕ} {cols : List ℕ} {w : List X} (h : P.Fits w (c::cols)) :
    P.Fits (left (P.pick c) w) [c] ∧ P.Fits (right (P.pick c) w) cols := by
  constructor
  · constructor
    · intro x hx
      obtain ⟨m,e⟩ := List.mem_filter.mp hx
      exact ⟨(h.1 x m).1, List.mem_singleton.mpr (of_decide_eq_true e)⟩
    · exact fun x hx y hy => h.2 _ (List.mem_filter.mp hx).1 _ (List.mem_filter.mp hy).1
  · constructor
    · intro x hx
      obtain ⟨m,e⟩ := List.mem_filter.mp hx
      have ne : P.color x ≠ c := by simpa [pick] using e
      exact ⟨(h.1 x m).1, (List.mem_cons.mp (h.1 x m).2).resolve_left ne⟩
    · exact fun x hx y hy => h.2 _ (List.mem_filter.mp hx).1 _ (List.mem_filter.mp hy).1

def pack : List ℕ → List X → Chain Y
  | [] => fun _ => b []
  | c::cols => splitMap (P.pick c) P.block (pack cols)

def slots (cols : List ℕ) := (cols.map P.cap).sum

theorem pack_empty (cols : List ℕ) : P.pack cols [] = b [] := by
  induction cols with
  | nil => rfl
  | cons c cols ih => simp [pack, splitMap, left, right, shuffle, block, ih]

theorem pack_ok {cols : List ℕ} {w : List X} (h : P.Fits w cols) :
    Len w.length (P.pack cols w) ∧
    d (P.pack cols w) = extend (P.pack cols) (faces w) ∧
    (P.slots cols < w.length → P.pack cols w = 0) := by
  induction cols generalizing w with
  | nil =>
    cases w with
    | nil => exact ⟨over_b rfl, by simp [pack, faces], fun e => (Nat.not_lt_zero _ e).elim⟩
    | cons x w => exact (List.not_mem_nil ((h.1 x List.mem_cons_self).2)).elim
  | cons c cols ih =>
    obtain ⟨l,r⟩ := P.parts h
    obtain ⟨a,b',e⟩ := P.block_ok l
    obtain ⟨a',b'',e'⟩ := ih r
    rw [pack]
    refine ⟨split_len _ _ _ _ a a', split_chain _ _ _ _ a b' b'', ?_⟩
    intro hi
    have len := lengths (P.pick c) w
    change P.cap c + P.slots cols < w.length at hi
    by_cases q : P.cap c < (left (P.pick c) w).length
    · rw [splitMap, e q, map_zero, LinearMap.zero_apply, smul_zero]
    · rw [splitMap, e' (by omega), map_zero, smul_zero]

theorem pack_map {a : X → X} {A : Y → Y} (nat : P.Natural a A)
    {cols : List ℕ} {w : List X} (h : P.Fits w cols) :
    P.pack cols (w.map a) = push A (P.pack cols w) := by
  induction cols generalizing w with
  | nil => simp [pack]
  | cons c cols ih =>
    obtain ⟨l,r⟩ := P.parts h
    rw [pack]
    refine split_map _ _ _ _ ?_ (P.block_map nat l) (ih r)
    intro x hx
    simp [pick, nat.color x (h.1 x hx).1]

end Colors
end BeilinsonSoule.Bar

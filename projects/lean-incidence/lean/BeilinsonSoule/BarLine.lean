module

public import BeilinsonSoule.BarAverage
public import BeilinsonSoule.Virtual

/-!
A finite signed path on a cyclic orbit. We use inverse coordinates so
simultaneous right translation of the coordinates acts on the left on words.
No order or choice of origin on a line is needed.
-/

@[expose] public section

noncomputable section

namespace BeilinsonSoule.Bar.Line

open Growth Classical

variable {G : Type*} [Group G] {g x y z : G}

def seg (g x : G) : ℕ → Chain G
  | 0 => 0
  | i+1 => seg g x i + b [(g^i*x)⁻¹,(g^(i+1)*x)⁻¹]

theorem seg_len (g x : G) (i : ℕ) : Len 2 (seg g x i) := by
  induction i with
  | zero => rw [seg]; exact over_zero
  | succ i ih => rw [seg]; exact ih.add (over_b rfl)

theorem seg_d (g x : G) (i : ℕ) :
    d (seg g x i) = b [(g^i*x)⁻¹] - b [x⁻¹] := by
  induction i with
  | zero => simp [seg]
  | succ i ih =>
    rw [seg, map_add, ih, d_b]
    simp [faces]

theorem seg_add (g x : G) (i k : ℕ) :
    seg g x (i+k) = seg g x i + seg g (g^i*x) k := by
  induction k with
  | zero => simp [seg]
  | succ k ih =>
    have e : ∀ l, g^(i+l)*x = g^l*(g^i*x) :=
      fun l => by rw [Nat.add_comm i, pow_add, mul_assoc]
    rw [Nat.add_succ i k, seg, ih, seg, add_assoc, Nat.add_assoc i k 1, e k, e (k+1)]

theorem seg_trans (g x a : G) (i : ℕ) :
    seg g (x*a⁻¹) i = trans a (seg g x i) := by
  induction i with
  | zero => simp [seg]
  | succ i ih =>
    rw [seg, ih, seg, map_add, trans_b]
    simp [mul_assoc]

def Bridge (g x y : G) (p : Chain G) :=
  ∃ i j : ℕ, g^i*x = g^j*y ∧ p = seg g x i - seg g y j

theorem extend_seg {i j : ℕ} (e : g^i*x = g^j*y) (k : ℕ) :
    g^(i+k)*x = g^(j+k)*y ∧
      seg g x (i+k) - seg g y (j+k) = seg g x i - seg g y j := by
  constructor
  · rw [Nat.add_comm i k, Nat.add_comm j k, pow_add, pow_add, mul_assoc, mul_assoc, e]
  · rw [seg_add, seg_add, e]
    abel

theorem unique (inj : Function.Injective (fun n : ℕ => g^n)) {p q : Chain G}
    (a : Bridge g x y p) (b' : Bridge g x y q) : p = q := by
  obtain ⟨i,j,e,rfl⟩ := a
  obtain ⟨k,l,f,rfl⟩ := b'
  obtain ⟨h, u⟩ := extend_seg e k
  obtain ⟨h', v⟩ := extend_seg f i
  rw [Nat.add_comm k i] at h' v
  have eq : j+k = l+i := inj (mul_right_cancel (h.symm.trans h'))
  rw [← u, ← v, eq]

theorem bridge_add {p q : Chain G} (a : Bridge g x y p) (b' : Bridge g y z q) :
    Bridge g x z (p+q) := by
  obtain ⟨i,j,e,rfl⟩ := a
  obtain ⟨k,l,f,rfl⟩ := b'
  obtain ⟨h,u⟩ := extend_seg e k
  obtain ⟨h',v⟩ := extend_seg f j
  rw [Nat.add_comm k j] at h' v
  refine ⟨_, _, h.trans h', ?_⟩
  rw [← u, ← v]
  abel

def path (g x y : G) : Chain G := Classical.epsilon (Bridge g x y)

theorem realizes (h : Same g x y) : Bridge g x y (path g x y) := by
  obtain ⟨i,j,e⟩ := h
  exact Classical.epsilon_spec (show ∃ p, Bridge g x y p from ⟨_,i,j,e,rfl⟩)

theorem path_len (h : Same g x y) : Len 2 (path g x y) := by
  obtain ⟨i,j,_,v⟩ := realizes h
  rw [v]
  exact (seg_len _ _ _).sub (seg_len _ _ _)

theorem path_d (h : Same g x y) : d (path g x y) = b [y⁻¹] - b [x⁻¹] := by
  obtain ⟨i,j,e,v⟩ := realizes h
  rw [v, map_sub, seg_d, seg_d, e]
  abel

theorem path_add (inj : Function.Injective (fun n : ℕ => g^n))
    (h : Same g x y) (k : Same g y z) :
    path g x y + path g y z = path g x z := by
  have a := bridge_add (realizes h) (realizes k)
  apply unique inj a
  obtain ⟨i,j,e,_⟩ := a
  exact realizes ⟨i,j,e⟩

theorem same_right (h : Same g x y) (a : G) : Same g (x*a) (y*a) := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨i,j,by rw [← mul_assoc, ← mul_assoc, e]⟩

theorem same_trans (h : Same g x y) (k : Same g y z) : Same g x z := by
  obtain ⟨i,j,e,_⟩ := bridge_add (realizes h) (realizes k)
  exact ⟨i,j,e⟩

theorem path_trans (inj : Function.Injective (fun n : ℕ => g^n))
    (h : Same g x y) (a : G) :
    path g (x*a⁻¹) (y*a⁻¹) = trans a (path g x y) := by
  apply unique inj (realizes (same_right h a⁻¹))
  obtain ⟨i,j,e,v⟩ := realizes h
  refine ⟨i,j,by rw [← mul_assoc, ← mul_assoc, e], ?_⟩
  rw [v, map_sub, seg_trans, seg_trans]

end BeilinsonSoule.Bar.Line

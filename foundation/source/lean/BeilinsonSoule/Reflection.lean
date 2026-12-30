module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Tactic.Abel

/-!
The signed computation of REFLECTION.md. The data are indexed by actual
pairs and pencils. The input identities concern one reflection, one face
or one list. The sums and the cancellation of retained entries are proved
here. Geometric realization of the data and comparison with K-theory
are outside this file.
-/

@[expose] public section

namespace BeilinsonSoule.Reflection

variable {X P M G B : Type*} [AddCommGroup G] [AddCommGroup B]

/-- A tuple in a signed sum. Reverse the ends for a negative occurrence. -/
structure Flag (X M : Type*) where
  x : X
  y : X
  z : X
  m : M
  n : M

def rows (f : M → X → X → G) (s : Flag X M) : G :=
  (f s.m s.x s.y + f s.m s.y s.z + f s.m s.z s.x) -
  (f s.n s.x s.y + f s.n s.y s.z + f s.n s.z s.x)

def rot (s : Flag X M) : Flag X M := ⟨s.y,s.z,s.x,s.m,s.n⟩

def cyclic (f : Flag X M → G) (s : Flag X M) : G :=
  f s + f (rot s) + f (rot (rot s))

def centres (p : X → P) (f : P → M → X → X → G) (s : Flag X M) : G :=
  cyclic (fun t => f (p t.x) t.m t.y t.z - f (p t.x) t.n t.y t.z) s

/-- Only the numerical labels of the pairs and the two ends are kept. -/
def labels (p : X → P) (e : M → P) (s : Flag X M) : Flag P P :=
  ⟨p s.x,p s.y,p s.z,e s.m,e s.n⟩

def numeric (A : P → P → P → P → G) (s : Flag P P) : G :=
  cyclic (fun t => A t.y t.x t.n t.m - A t.x t.y t.n t.m) s

def low (p : X → P) (e : M → P) (A : P → P → P → P → G)
    (k : P → X → P → G) (x y : X) (m n : M) : G :=
  A (p x) (p y) (e n) (e m) - k (p x) y (e m) + k (p x) y (e n)

def retained (p : X → P) (e : M → P) (f : P → M → X → X → G)
    (k : P → X → P → G) (m : M) (x y : X) : G :=
  f (p x) m x y + f (p y) m x y + k (p x) y (e m) - k (p y) x (e m)

theorem retained_flip (p : X → P) (e : M → P)
    (f : P → M → X → X → G) (k : P → X → P → G)
    (flip : ∀ a m x y, f a m y x = - f a m x y) (m : M) (x y : X) :
    retained p e f k m y x = - retained p e f k m x y := by
  unfold retained
  rw [flip (p y) m x y,flip (p x) m x y]
  abel

/-- At one centre use a cone identity at each end and the three low
faces of the edge. The low face at the centre itself vanishes. -/
theorem one_centre (p : X → P) (e : M → P) (A : P → P → P → P → G)
    (k : P → X → P → G) (f : P → M → X → X → G) (s : Flag X M)
    (bm bn edge tm tn : G)
    (hm : bm = tm - (f (p s.x) s.m s.y s.z + f (p s.x) s.m s.z s.x +
      f (p s.x) s.m s.x s.y))
    (hn : bn = tn - (f (p s.x) s.n s.y s.z + f (p s.x) s.n s.z s.x +
      f (p s.x) s.n s.x s.y))
    (he : edge = tm - tn - low p e A k s.x s.y s.m s.n +
      low p e A k s.x s.z s.m s.n) :
    bm - bn - edge =
      - rows (f (p s.x)) s + low p e A k s.x s.y s.m s.n -
        low p e A k s.x s.z s.m s.n := by
  rw [hm, hn, he]
  unfold rows
  abel

/-- The factor 3 and the negative sign are forced by the local identities. -/
theorem three_centres (p : X → P) (e : M → P) (A : P → P → P → P → G)
    (k : P → X → P → G) (f : P → M → X → X → G) (s : Flag X M) (value : G)
    (local_eq : ∀ t, t = s ∨ t = rot s ∨ t = rot (rot s) →
      value = - rows (f (p t.x)) t + low p e A k t.x t.y t.m t.n -
        low p e A k t.x t.z t.m t.n) :
    (3 : ℕ) • value + centres p f s + numeric A (labels p e s) +
      rows (retained p e f k) s = 0 := by
  have eq : (3 : ℕ) • value = value + value + value := by abel
  rw [eq]
  conv_lhs =>
    enter [1,1,1,1,1]
    rw [local_eq s (Or.inl rfl)]
  conv_lhs =>
    enter [1,1,1,1,2]
    rw [local_eq (rot s) (Or.inr (Or.inl rfl))]
  conv_lhs =>
    enter [1,1,1,2]
    rw [local_eq (rot (rot s)) (Or.inr (Or.inr rfl))]
  simp only [low, rows, centres, numeric, cyclic, labels, retained, rot]
  abel

/-- A direct calculation of the six faces of (1). The terms depending
on the ratio of cubic functions agree on each pair of opposite ends. -/
theorem faces (p : X → P) (d : G →+ B)
    (f : P → M → X → X → G) (r : M → X → X → B)
    (a : P → M → X → X → B) (b : P → M → X → B) (s : Flag X M)
    (face : ∀ t, t = s ∨ t = rot s ∨ t = rot (rot s) → ∀ m, m = t.m ∨ m = t.n →
      d (f (p t.x) m t.y t.z) =
        r m t.y t.z - a (p t.x) m t.y t.z + b (p t.x) m t.z - b (p t.x) m t.y)
    (opp : ∀ t, t = s ∨ t = rot s ∨ t = rot (rot s) →
      a (p t.x) t.m t.y t.z = a (p t.x) t.n t.y t.z) :
    d (centres p f s) = rows (fun m x y => r m x y + b (p y) m x - b (p x) m y) s := by
  let L : Flag X M → G := fun t => f (p t.x) t.m t.y t.z - f (p t.x) t.n t.y t.z
  change d (L s + L (rot s) + L (rot (rot s))) = _
  have aux (t : Flag X M) (h : t = s ∨ t = rot s ∨ t = rot (rot s)) :
      d (L t) =
       (r t.m t.y t.z + b (p t.x) t.m t.z - b (p t.x) t.m t.y) -
       (r t.n t.y t.z + b (p t.x) t.n t.z - b (p t.x) t.n t.y) := by
    unfold L
    rw [map_sub, face t h t.m (Or.inl rfl), face t h t.n (Or.inr rfl), opp t h]
    abel
  rw [map_add, map_add, aux s (Or.inl rfl), aux (rot s) (Or.inr (Or.inl rfl)),
    aux (rot (rot s)) (Or.inr (Or.inr rfl))]
  simp only [rows, rot]
  abel

def total {S : Type*} (f : S → G) : List S → G
  | [] => 0
  | x :: xs => f x + total f xs

theorem closed (p : X → P) (d : G →+ B) (f : P → M → X → X → G)
    (g : M → X → X → B) (l : List (Flag X M))
    (ok : ∀ s ∈ l, d (centres p f s) = rows g s)
    (marked : total (rows g) l = 0) : d (total (centres p f) l) = 0 := by
  rw [← marked]
  clear marked
  induction l with
  | nil => simp [total]
  | cons s l ih =>
    rw [total, total, map_add, ok s (by simp), ih (fun t ht => ok t (by simp [ht]))]

theorem formula (p : X → P) (e : M → P) (A : P → P → P → P → G)
    (k : P → X → P → G) (f : P → M → X → X → G)
    (l : List (Flag X M)) (value : Flag X M → G)
    (local_eq : ∀ s ∈ l, ∀ t, t = s ∨ t = rot s ∨ t = rot (rot s) →
      value s = - rows (f (p t.x)) t + low p e A k t.x t.y t.m t.n -
        low p e A k t.x t.z t.m t.n)
    (marked : total (rows (retained p e f k)) l = 0) :
    (3 : ℕ) • total value l =
      - total (centres p f) l - total (fun s => numeric A (labels p e s)) l := by
  suffices h : (3 : ℕ) • total value l + total (centres p f) l +
      total (fun s => numeric A (labels p e s)) l + total (rows (retained p e f k)) l = 0 by
    rw [marked,add_zero] at h
    calc
      _ = ((3 : ℕ) • total value l + total (centres p f) l +
          total (fun s => numeric A (labels p e s)) l) - total (centres p f) l -
          total (fun s => numeric A (labels p e s)) l := by abel
      _ = _ := by rw [h,zero_sub]
  clear marked
  induction l with
  | nil => simp [total]
  | cons s l ih =>
    have h := three_centres p e A k f s (value s) (local_eq s (by simp))
    specialize ih (fun t ht => local_eq t (by simp [ht]))
    simp only [total, nsmul_add]
    rw [← add_zero (0 : G)]
    conv_rhs =>
      enter [1]
      rw [← h]
    conv_rhs =>
      enter [2]
      rw [← ih]
    abel

end BeilinsonSoule.Reflection

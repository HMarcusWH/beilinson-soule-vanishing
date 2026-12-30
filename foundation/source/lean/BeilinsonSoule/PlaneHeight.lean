module

public import BeilinsonSoule.MovingSeams

/-!
Ascending construction of one edge potential at every plane.
The labels of a triangle are common rulings on a resolution.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Plane

variable {P X V : Type*} [AddCommGroup V]

abbrev Cost (P X V : Type*) := P → P → X → X → X → V
abbrev Pairing (P X V : Type*) := P → X → X → V

def tri (g : Pairing P X V) (v : P) (x y z : X) :=
  g v y z - g v x z + g v x y

def gradient (g : Pairing P X V) : Cost P X V :=
  fun v w x y z => tri g v x y z - tri g w x y z

/-- The order on the rulings is a,x,y,z,b. The plane missing b is v. -/
def ten (f : Cost P X V) (v w i j k : P) (a x y z b : X) :=
  f v w x y z - f v i a y z + f v j a x z - f v k a x y +
    (f w i y z b - f w j x z b + f w k x y b) +
    (f i j a z b - f i k a y b + f j k a x b)

theorem ten_gradient (g : Pairing P X V) (v w i j k : P) (a x y z b : X) :
    ten (gradient g) v w i j k a x y z b = 0 := by
  simp only [ten,gradient,tri]
  abel

theorem restore (g : Pairing P X V) (f : Cost P X V)
    {v w i j k : P} {a x y z b : X}
    (ht : ten f v w i j k a x y z b = 0)
    (wi : f w i y z b = gradient g w i y z b)
    (wj : f w j x z b = gradient g w j x z b)
    (wk : f w k x y b = gradient g w k x y b)
    (ij : f i j a z b = gradient g i j a z b)
    (ik : f i k a y b = gradient g i k a y b)
    (jk : f j k a x b = gradient g j k a x b) :
    f v w x y z + tri g w x y z =
    (f v i a y z + tri g i a y z) - (f v j a x z + tri g j a x z) +
      (f v k a x y + tri g k a x y) := by
  simp only [ten,wi,wj,wk,ij,ik,jk,gradient,tri] at ht
  simp only [tri]
  rw [← sub_eq_zero]
  convert ht using 1
  abel

/-- A partial edge correspondence is made total by staying put. -/
structure Atlas (P X V : Type*) [AddCommGroup V] where
  ht : P → ℕ
  peak : P → X
  nxt : P → X → X → X → P
  f : Cost P X V
  back : ∀ v x y z, nxt (nxt v x y z) x y z = v
  unique : ∀ v w, ht v = ht w → v = w
  stay : ∀ v x z, nxt v x x z = v
  swap : ∀ v x y z, nxt v x y z = nxt v y x z
  turn : ∀ v x y z, nxt v x y z = nxt v x z y
  reverse : ∀ v w x y z, f v w x y z = - f w v x y z
  same : ∀ v x y z, f v v x y z = 0
  swapF : ∀ v w x y z, f v w x y z = - f v w y x z
  turnF : ∀ v w x y z, f v w x y z = - f v w x z y
  complete : ∀ v w x y z, nxt v x y z = w → ht w < ht v →
    ∀ a, a = peak v → a ≠ x → a ≠ y → a ≠ z →
    ∃ i j k b, nxt v a y z = i ∧ nxt v a x z = j ∧ nxt v a x y = k ∧
      ht i < ht v ∧ ht j < ht v ∧ ht k < ht v ∧
      nxt w y z b = i ∧ nxt w x z b = j ∧ nxt w x y b = k ∧
      nxt i a z b = j ∧ nxt i a y b = k ∧ nxt j a x b = k ∧
      ten f v w i j k a x y z b = 0

namespace Atlas

variable (A : Atlas P X V)

def step (g : Pairing P X V) (v : P) (x y z : X) : V :=
  let w := A.nxt v x y z
  if A.ht w < A.ht v then A.f v w x y z + tri g w x y z else 0

def skew (g : Pairing P X V) := ∀ v x y, g v x y = -g v y x

theorem step_swap (g : Pairing P X V) (hg : skew g) (v : P) (x y z : X) :
    A.step g v x y z = - A.step g v y x z := by
  unfold step
  rw [A.swap v x y z]
  simp only
  split
  · rw [A.swapF v _ x y z]
    unfold tri
    rw [hg _ x y]
    abel
  · rw [neg_zero]

theorem step_turn (g : Pairing P X V) (hg : skew g) (v : P) (x y z : X) :
    A.step g v x y z = - A.step g v x z y := by
  unfold step
  rw [A.turn v x y z]
  simp only
  split
  · rw [A.turnF v _ x y z]
    unfold tri
    rw [hg _ y z]
    abel
  · rw [neg_zero]

theorem step_stay (g : Pairing P X V) (v : P) (x y : X) :
    A.step g v x x y = 0 := by
  simp [step,A.stay]

def Solved (g : Pairing P X V) (n : ℕ) :=
  ∀ v w x y z, A.nxt v x y z = w → A.ht v < n → A.ht w < n →
     A.f v w x y z = gradient g v w x y z

theorem cone (g : Pairing P X V) (hg : skew g) (v w : P)
    (x y z : X) (hw : A.nxt v x y z = w) (lt : A.ht w < A.ht v)
    (done : A.Solved g (A.ht v)) :
    A.step g v x y z =
      A.step g v (A.peak v) y z - A.step g v (A.peak v) x z +
        A.step g v (A.peak v) x y := by
  by_cases hx : A.peak v = x
  · rw [hx,A.step_stay,A.step_stay,sub_zero,add_zero]
  by_cases hy : A.peak v = y
  · rw [hy,A.step_stay,A.step_turn g hg v y x y,A.step_stay,
      A.step_swap g hg v y x z]
    abel
  by_cases hz : A.peak v = z
  · rw [hz,A.step_turn g hg v z y z,A.step_stay]
    rw [A.step_turn g hg v z x z,A.step_stay,A.step_swap g hg v z x y,
      A.step_turn g hg v x z y]
    abel
  obtain ⟨i,j,k,b,hi,hj,hk,li,lj,lk,wi,wj,wk,ij,ik,jk,ht⟩ :=
    A.complete v w x y z hw lt _ rfl hx hy hz
  simp only [step,hw,hi,hj,hk,ite_eq_left lt,ite_eq_left li,ite_eq_left lj,ite_eq_left lk]
  exact restore g A.f ht (done _ _ _ _ _ wi lt li) (done _ _ _ _ _ wj lt lj)
    (done _ _ _ _ _ wk lt lk) (done _ _ _ _ _ ij li lj)
    (done _ _ _ _ _ ik li lk) (done _ _ _ _ _ jk lj lk)

def stage : ℕ → Pairing P X V
  | 0 => fun _ _ _ => 0
  | n+1 => fun v x y =>
    if A.ht v = n then A.step (stage n) v (A.peak v) x y else stage n v x y

theorem stage_skew (n : ℕ) : skew (A.stage n) := by
  induction n with
  | zero => intro v x y; simp [stage]
  | succ n ih =>
    intro v x y
    simp only [stage]
    split
    · exact A.step_turn _ ih _ _ _ _
    · exact ih _ _ _

theorem higher {n : ℕ} (h : A.Solved (A.stage n) n)
    (v w : P) (x y z : X) (hw : A.nxt v x y z = w)
    (hv : A.ht v = n) (lt : A.ht w < n) :
    A.f v w x y z = gradient (A.stage (n+1)) v w x y z := by
  have old : A.Solved (A.stage n) (A.ht v) := by rw [hv]; exact h
  have r := A.cone _ (A.stage_skew n) v w x y z hw (by omega) old
  have e : A.step (A.stage n) v x y z = A.f v w x y z + tri (A.stage n) w x y z := by
    simp only [step,hw,hv,ite_eq_left lt]
  rw [e] at r
  simp only [gradient,tri,stage,hv,ite_eq_right (ne_of_lt lt)]
  exact (eq_sub_iff_add_eq.mpr r)

theorem stage_solved (n : ℕ) : A.Solved (A.stage n) n := by
  induction n with
  | zero =>
    intro v w x y z _ hv
    omega
  | succ n h =>
    intro v w x y z hw hv hlt
    by_cases v0 : A.ht v = n
    · by_cases w0 : A.ht w = n
      · have d := A.unique _ _ (v0.trans w0.symm)
        rw [← d,A.same,gradient,sub_self]
      exact A.higher h _ _ _ _ _ hw v0 (by omega)
    by_cases w0 : A.ht w = n
    · have bk := A.back v x y z
      rw [hw] at bk
      rw [A.reverse,A.higher h _ _ _ _ _ bk w0 (by omega)]
      simp only [gradient,neg_sub]
    rw [h v w x y z hw (by omega) (by omega)]
    simp only [gradient,tri,stage,ite_eq_right v0,ite_eq_right w0]

theorem local_solution (n : ℕ) : ∃ g, skew g ∧ A.Solved g n :=
  ⟨_,A.stage_skew n,A.stage_solved n⟩

theorem stable (v : P) (n : ℕ) (h : A.ht v < n) :
    A.stage n v = A.stage (A.ht v + 1) v := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : A.ht v = n
    · rw [eq]
    funext x y
    have e : A.stage (n+1) v x y = A.stage n v x y := by
      simp only [stage,ite_eq_right eq]
    rw [e,ih (by omega)]

def solution : Pairing P X V := fun v => A.stage (A.ht v+1) v

theorem solution_skew : skew A.solution :=
  fun v x y => A.stage_skew (A.ht v+1) v x y

theorem integrate (v w : P) (x y z : X) (hw : A.nxt v x y z = w) :
    A.f v w x y z = gradient A.solution v w x y z := by
  let n := A.ht v + A.ht w + 1
  have hv : A.ht v < n := by unfold n; omega
  have ht : A.ht w < n := by unfold n; omega
  have r := A.stage_solved n v w x y z hw hv ht
  simp only [gradient,tri,A.stable v n hv,A.stable w n ht] at r
  exact r

theorem closed [Module ℚ V] {I : Type*} (s : Finset I)
    (v w : I → P) (x y z : I → X) (c : I → ℚ)
    (he : ∀ i ∈ s, A.nxt (v i) (x i) (y i) (z i) = w i)
    (cycle : ∀ g : Pairing P X V, skew g →
      ∑ i ∈ s, c i • gradient g (v i) (w i) (x i) (y i) (z i) = 0) :
    ∑ i ∈ s, c i • A.f (v i) (w i) (x i) (y i) (z i) = 0 := by
  refine Eq.trans ?_ (cycle _ A.solution_skew)
  exact Finset.sum_congr rfl fun i hi => by rw [A.integrate _ _ _ _ _ (he i hi)]

end Atlas
end BeilinsonSoule.Plane

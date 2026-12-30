module

public import BeilinsonSoule.PlaneHeight

/-!
Forgetting the individual marks when a plane centre meets the cubic.
The four-face rows of an affected pentad vanish separately.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Plane

variable {P X Y V : Type*} [AddCommGroup V]

abbrev Evaluation (P X V : Type*) := P → X → X → X → V

def jump (e : Evaluation P X V) : Cost P X V :=
  fun v w x y z => e v x y z - e w x y z

def tetra (e : Evaluation P X V) (v : P) (a x y z : X) :=
  e v x y z - e v a y z + e v a x z - e v a x y

theorem jump_ten (e : Evaluation P X V) (v w i j k : P) (a x y z b : X) :
    ten (jump e) v w i j k a x y z b =
      tetra e v a x y z + tetra e w x y z b - tetra e i a y z b +
        tetra e j a x z b - tetra e k a x y b := by
  simp only [jump,ten,tetra]
  abel

structure Values (P X Y V : Type*) [AddCommGroup V] where
  fibre : P → X → Y
  B : Evaluation P Y V
  good : P → Prop
  bad : ∀ v, ¬good v → ∀ u s t, B v u s t = 0
  eq12 : ∀ v u t, B v u u t = 0
  swap : ∀ v u s t, B v u s t = - B v s u t
  turn : ∀ v u s t, B v u s t = - B v u t s

namespace Values

variable (A : Values P X Y V)

def eval : Evaluation P X V :=
  fun v x y z => A.B v (A.fibre v x) (A.fibre v y) (A.fibre v z)

def available (v : P) (x y z : X) :=
  A.good v ∧ A.fibre v x ≠ A.fibre v y ∧ A.fibre v x ≠ A.fibre v z ∧
    A.fibre v y ≠ A.fibre v z

def valid (v : P) (a x y z : X) :=
  A.available v x y z ∧ A.fibre v a ≠ A.fibre v x ∧
    A.fibre v a ≠ A.fibre v y ∧ A.fibre v a ≠ A.fibre v z

theorem eq13 (v : P) (u s : Y) : A.B v u s u = 0 := by
  rw [A.turn,A.eq12,neg_zero]

theorem eq23 (v : P) (u s : Y) : A.B v u s s = 0 := by
  rw [A.swap,A.eq13,neg_zero]

theorem killed {v : P} {x y z : X} (h : ¬A.available v x y z) :
    A.eval v x y z = 0 := by
  unfold eval
  by_cases hv : A.good v
  · by_cases r : A.fibre v x = A.fibre v y
    · rw [r,A.eq12]
    by_cases t : A.fibre v x = A.fibre v z
    · rw [t,A.eq13]
    by_cases u : A.fibre v y = A.fibre v z
    · rw [u,A.eq23]
    exact False.elim (h ⟨hv,r,t,u⟩)
  exact A.bad _ hv _ _ _

theorem missing {v w : P} {x y z : X}
    (hv : ¬A.available v x y z) (hw : ¬A.available w x y z) :
    jump A.eval v w x y z = 0 := by
  rw [jump,A.killed hv,A.killed hw,sub_zero]

theorem collapsed {v : P} {a x y z : X} (h : ¬A.valid v a x y z) :
    tetra A.eval v a x y z = 0 := by
  simp only [tetra,eval]
  by_cases hv : A.good v
  · by_cases ax : A.fibre v a = A.fibre v x
    · rw [ax,A.eq12,A.eq12]; abel
    by_cases ay : A.fibre v a = A.fibre v y
    · rw [ay,A.eq12,A.eq13,A.swap v (A.fibre v y) (A.fibre v x)]; abel
    by_cases az : A.fibre v a = A.fibre v z
    · rw [az,A.eq13,A.eq13,A.swap v (A.fibre v z) (A.fibre v x) (A.fibre v y),
        A.turn v (A.fibre v x) (A.fibre v z)]; abel
    by_cases xy : A.fibre v x = A.fibre v y
    · rw [xy,A.eq12,A.eq23]; abel
    by_cases xz : A.fibre v x = A.fibre v z
    · rw [xz,A.eq13,A.eq23,A.turn v (A.fibre v a) (A.fibre v y)]; abel
    by_cases yz : A.fibre v y = A.fibre v z
    · rw [yz,A.eq23,A.eq23]; abel
    exact False.elim (h ⟨⟨hv,xy,xz,yz⟩,ax,ay,az⟩)
  simp [A.bad v hv]

theorem projected {v w i j k : P} {a x y z b : X}
    (hm : ¬A.valid v a x y z) (hn : ¬A.valid w x y z b)
    (hi : ¬A.valid i a y z b) (hj : ¬A.valid j a x z b) (hk : ¬A.valid k a x y b) :
    ten (jump A.eval) v w i j k a x y z b = 0 := by
  rw [jump_ten,A.collapsed hm,A.collapsed hn,A.collapsed hi,A.collapsed hj,A.collapsed hk]
  abel

end Values

/-- At the highest plane, replacing any one of the marks by the heaviest
one preserves strict descent. -/
theorem descending {d x y z a : ℤ} (h : 2*d-x-y-z < d) (hx : x ≤ a)
    (hy : y ≤ a) (hz : z ≤ a) :
    2*d-a-y-z < d ∧ 2*d-a-x-z < d ∧ 2*d-a-x-y < d := by omega

/-- Apply an integral functional positive on the translation, and bound
the finitely many original curve labels from above. -/
theorem degree_growth {I : Type*} (s : Finset I) (b j q : I → ℤ)
    (d r t m M Q : ℤ)
    (hd : 1 ≤ d) (hr : 0 ≤ r) (ht : 1 ≤ t) (hm : -m ≤ M)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hj : ∀ i ∈ s, 0 ≤ j i)
    (hq : ∀ i ∈ s, q i ≤ Q)
    (hdeg : ∑ i ∈ s, b i = 3 * (d-1))
    (hs : (3*r + ∑ i ∈ s, b i * j i) * t =
      (1-d)*m + ∑ i ∈ s, b i * q i) :
    3*r ≤ (d-1)*(M+3*Q) := by
  have pos : 0 ≤ ∑ i ∈ s, b i * j i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hb i hi) (hj i hi)
  have bd : ∑ i ∈ s, b i * q i ≤ (∑ i ∈ s, b i) * Q := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hq i hi) (hb i hi)
  rw [hdeg] at bd
  calc
    3*r ≤ 3*r + ∑ i ∈ s, b i * j i := by omega
    _ ≤ (3*r + ∑ i ∈ s, b i * j i) * t :=
      le_mul_of_one_le_right (by omega) ht
    _ = _ := hs
    _ ≤ (d-1)*M + 3*(d-1)*Q := by
      rw [show (1-d)*m = (d-1)*(-m) by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left hm (by omega)) bd
    _ = (d-1)*(M+3*Q) := by ring

end BeilinsonSoule.Plane

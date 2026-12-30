module

public import BeilinsonSoule.SixCocycle

/-!
Symmetric third differences on any abelian group. We integrate a
family of symmetric two-cocycles, with no regularity or torsion
hypotheses. A common retraction to the additive functions corrects
all the first primitives simultaneously.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Plane.Differences
open BeilinsonSoule.Six

variable {T : Type*} [AddCommGroup T]

def asFunction : (T →+ ℚ) →ₗ[ℚ] (T → ℚ) where
  toFun f x := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem projection (T : Type*) [AddCommGroup T] :
    ∃ P : (T → ℚ) →ₗ[ℚ] (T →+ ℚ),
      ∀ f : T → ℚ, (∀ a b, f (a+b) = f a + f b) → ∀ t, P f t = f t := by
  obtain ⟨P,hP⟩ := (asFunction (T:=T)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun f g h => AddMonoidHom.ext (fun x => congrFun h x)))
  refine ⟨P,fun f hf t => ?_⟩
  let a := AddMonoidHom.mk' f hf
  have h : P (asFunction a) = a := DFunLike.congr_fun hP a
  exact DFunLike.congr_fun h t

structure Third (T : Type*) [AddCommGroup T] where
  row : T → SymCocycle T
  swap : ∀ x y z, (row x).val y z = (row y).val x z

namespace Third

variable (b : Third T)

def val (x y z : T) : ℚ := (b.row x).val y z

theorem sym12 (x y z : T) : b.val x y z = b.val y x z := b.swap x y z

theorem sym23 (x y z : T) : b.val x y z = b.val x z y := (b.row x).sym y z

theorem rot (x y z : T) : b.val x y z = b.val z x y := by
  rw [b.sym23 x,b.sym12]

theorem cocycle (x y z t : T) :
    b.val x y z + b.val x (y+z) t = b.val x y (z+t) + b.val x z t :=
  (b.row x).coc y z t

theorem fourth (x y z t : T) :
    b.val x z t + b.val y z t - b.val (x+y) z t =
      b.val x y z + b.val x y t - b.val x y (z+t) := by
  have ht := b.cocycle t x y z
  rw [← b.rot x y t,← b.rot (x+y) z t,← b.rot x (y+z) t,← b.rot y z t] at ht
  linarith only [ht,b.cocycle x y z t]

theorem primitives :
    ∃ g : T → T → ℚ,
      (∀ x y z, g x y + g x z - g x (y+z) = b.val x y z) ∧
      (∀ x y z, g x z + g y z - g (x+y) z = b.val x y z) := by
  have hh : ∀ x : T, ∃ f : T → ℚ, ∀ y z, f y + f z - f (y+z) = b.val x y z :=
    fun x => (b.row x).integrate
  choose f hf using hh
  let e (x t : T) := f x t - f t x
  have de (x y t : T) :
      (e x + e y - e (x+y)) t = f x t + f y t - f (x+y) t - b.val x y t := by
    simp only [Pi.sub_apply,Pi.add_apply,e]
    linarith only [hf t x y,b.rot x y t]
  have add (x y z t : T) :
      (e x + e y - e (x+y)) (z+t) =
        (e x + e y - e (x+y)) z + (e x + e y - e (x+y)) t := by
    rw [de,de,de]
    linarith only [hf x z t,hf y z t,hf (x+y) z t,b.fourth x y z t]
  obtain ⟨P,hP⟩ := projection T
  refine ⟨fun x y => f x y - P (e x) y,?_,?_⟩
  · intro x y z
    dsimp only
    rw [map_add]
    linarith only [hf x y z]
  · intro x y z
    have h := (hP _ (add x y) z).trans (de x y z)
    rw [map_sub,map_add,AddMonoidHom.sub_apply,AddMonoidHom.add_apply] at h
    dsimp only
    linarith only [h]

theorem symmetric :
    ∃ a : SymCocycle T, ∀ x y z, a.val x y + a.val x z - a.val x (y+z) = b.val x y z := by
  obtain ⟨g,hl,hr⟩ := b.primitives
  let a (x y : T) := (g x y + g y x)/2
  have sym (x y : T) : a x y = a y x := by unfold a; rw [add_comm]
  have d (x y z : T) : a x y + a x z - a x (y+z) = b.val x y z := by
    unfold a
    linarith only [hl x y z,hr y z x,b.rot y z x]
  have n (x : T) : a 0 x = 0 := by
    have h := d x 0 0
    have hx : b.val x 0 0 = 0 := (b.row x).norm 0
    rw [zero_add,hx,add_sub_cancel_right] at h
    exact (sym 0 x).trans h
  have c (x y z : T) : a x y + a (x+y) z = a x (y+z) + a y z := by
    have h := d z x y
    rw [sym z x,sym z y,sym z (x+y),← b.rot x y z] at h
    linarith only [h,d x y z]
  exact ⟨⟨a,n,sym,c⟩,d⟩

theorem integrate :
    ∃ h : T → ℚ, h 0 = 0 ∧ ∀ x y z,
      b.val x y z =
        h x + h y + h z - h (x+y) - h (x+z) - h (y+z) + h (x+y+z) := by
  obtain ⟨a,ha⟩ := b.symmetric
  obtain ⟨h,hh⟩ := a.integrate
  refine ⟨h,?_,?_⟩
  · simpa only [zero_add,add_sub_cancel_right,a.norm] using hh 0 0
  · intro x y z
    rw [add_assoc x y z]
    linarith only [ha x y z,hh x y,hh x z,hh x (y+z)]

end Third

/-- Pair a scalar function with (1 - σₚ) applied to a product of two
augmentation differences. This consists of two parallelograms. -/
def normal (w : T → ℚ) (p y z : T) : ℚ :=
  w (y+z) - w y - w z + w 0 - (w (p-(y+z)) - w (p-y) - w (p-z) + w p)

/-- The three comparisons around the pairs pq, pr, qr. -/
def triangle (a : T → T → T → ℚ) : Prop :=
  ∀ p q r z, a p (-q) z - a p (-r) z + (a q (-r) z - a q (-p) z) +
    (a r (-p) z - a r (-q) z) = 0

def rows (a : T → T → T → ℚ) : Prop :=
  (∀ p y, a p 0 y = 0) ∧
  (∀ p y z, a p y z = a p z y) ∧
  (∀ p x y z, a p x y + a p (x+y) z = a p x (y+z) + a p y z)

theorem normal_rows (w : T → ℚ) : rows (normal w) := by
  refine ⟨?_,?_,?_⟩
  · intro p y
    simp only [normal,zero_add,sub_zero]
    ring
  · intro p y z
    simp only [normal,add_comm y z]
    ring
  · intro p x y z
    simp only [normal,add_assoc]
    ring

theorem normal_triangle (w : T → ℚ) : triangle (normal w) := by
  intro p q r z
  have step (x t : T) : x - (-t+z) = x+t-z := by abel
  simp only [normal,step,sub_neg_eq_add,add_comm q p,add_comm r p,add_comm r q]
  ring

theorem normal_fixed (w : T → ℚ) (y z : T) : normal w (y+z) y z = 0 := by
  simp only [normal,sub_self,add_sub_cancel_left,add_sub_cancel_right]
  ring

def fromRows {a : T → T → T → ℚ} (ha : rows a) (ht : triangle a) : Third T where
  row x :=
    { val := fun y z => a (-x) y z - a 0 y z
      norm := fun y => by rw [ha.1,ha.1,sub_self]
      sym := fun y z => by rw [ha.2.1 (-x) y z,ha.2.1 0 y z]
      coc := fun y z t => by linarith only [ha.2.2 (-x) y z t,ha.2.2 0 y z t] }
  swap x y z := by
    have h := ht (-x) (-y) 0 z
    simp only [neg_neg,neg_zero,ha.1] at h
    dsimp only
    linarith only [h]

theorem characterize (a : T → T → T → ℚ) :
    (∃ w, a = normal w) ↔ rows a ∧ triangle a ∧ ∀ y z, a (y+z) y z = 0 := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨normal_rows w,normal_triangle w,normal_fixed w⟩
  · rintro ⟨ha,ht,hd⟩
    obtain ⟨h,h0,hh⟩ := (fromRows ha ht).integrate
    refine ⟨fun t => -h (-t),?_⟩
    funext p y z
    have e₁ := hh (-p) y z
    have e₂ := hh (-(y+z)) y z
    have sy : -(y+z)+y = -z := by abel
    have sz : -(y+z)+z = -y := by abel
    have sp (u : T) : -(p-u) = -p+u := by abel
    simp only [Third.val,fromRows,neg_neg,hd,sy,sz,neg_add_cancel,h0] at e₁ e₂
    simp only [normal,neg_zero,h0,sp,← add_assoc (-p) y z]
    linarith only [e₁,e₂]

end BeilinsonSoule.Plane.Differences

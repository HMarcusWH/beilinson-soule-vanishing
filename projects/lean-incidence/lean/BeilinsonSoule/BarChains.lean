module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Abel

/-!
Rational augmented ordered chains. Length u is homological degree u-1.
This includes the empty word. All sums have finite support.
-/

@[expose] public section

noncomputable section

namespace BeilinsonSoule.Bar

open Finset

abbrev Chain (X : Type*) := List X →₀ ℚ

variable {X Y Z : Type*} {M : Type*} [AddCommGroup M] [Module ℚ M]

def b (w : List X) : Chain X := Finsupp.single w 1

def extend (f : List X → M) : Chain X →ₗ[ℚ] M := Finsupp.linearCombination ℚ f

@[simp] theorem eval (f : List X → M) (w : List X) : extend f (b w) = f w := by
  rw [extend, b, Finsupp.linearCombination_single, one_smul]

theorem expand (z : Chain X) : ∑ w ∈ z.support, z w • b w = z := by
  have e : ∀ w, z w • b w = Finsupp.single w (z w) := by
    intro w
    simp [b, smul_eq_mul]
  simp only [e]
  exact Finsupp.sum_single z

def Over (P : List X → Prop) (z : Chain X) := ∀ w ∈ z.support, P w

abbrev Len (n : ℕ) (z : Chain X) := Over (fun w => w.length = n) z

variable {P Q : List X → Prop} {z z' : Chain X} {w : List X}

theorem over_b (h : P w) : Over P (b w) := by
  intro u hu
  have e : u = w := mem_singleton.mp (Finsupp.support_single_subset hu)
  exact e.symm ▸ h

theorem over_zero : Over P 0 := by simp [Over]

theorem Over.weaken (h : Over P z) (e : ∀ w, P w → Q w) : Over Q z :=
  fun w hw => e w (h w hw)

theorem Over.add (a : Over P z) (c : Over P z') : Over P (z+z') := by
  classical
  intro w hw
  exact (mem_union.mp (Finsupp.support_add hw)).elim (a w) (c w)

theorem Over.sub (a : Over P z) (c : Over P z') : Over P (z-z') := by
  classical
  intro w hw
  exact (mem_union.mp (Finsupp.support_sub hw)).elim (a w) (c w)

theorem Over.scale (a : Over P z) (r : ℚ) : Over P (r • z) :=
  fun w hw => a w (Finsupp.support_smul hw)

theorem over_sum {ι : Type*} {s : Finset ι} {f : ι → Chain X}
    (h : ∀ i ∈ s, Over P (f i)) : Over P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact over_zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun a ha => h a (mem_insert_of_mem ha)))

theorem Over.bind {R : List Y → Prop} (h : Over P z) (L : Chain X →ₗ[ℚ] Chain Y)
    (e : ∀ w, P w → Over R (L (b w))) : Over R (L z) := by
  rw [← expand z, map_sum]
  apply over_sum
  intro w hw
  rw [map_smul]
  exact (e w (h w hw)).scale _

theorem Over.ext (h : Over P z) (L R : Chain X →ₗ[ℚ] M)
    (e : ∀ w, P w → L (b w) = R (b w)) : L z = R z := by
  conv_lhs => rw [← expand z, map_sum]
  conv_rhs => rw [← expand z, map_sum]
  apply sum_congr rfl
  intro w hw
  rw [map_smul, map_smul, e w (h w hw)]

theorem over_all (z : Chain X) : Over (fun _ => True) z := fun _ _ => trivial

theorem on_words (L R : Chain X →ₗ[ℚ] M) (e : ∀ w, L (b w) = R (b w)) (z : Chain X) :
    L z = R z := (over_all z).ext L R (fun w _ => e w)

def push (f : X → Y) : Chain X →ₗ[ℚ] Chain Y := extend (fun w => b (w.map f))

@[simp] theorem push_b (f : X → Y) (w : List X) :
    push f (b w) = b (w.map f) := eval _ _

theorem Over.push (h : Over P z) {R : List Y → Prop} (f : X → Y)
    (e : ∀ w, P w → R (w.map f)) : Over R (Bar.push f z) := by
  refine h.bind (Bar.push f) ?_
  intro w hw
  rw [push_b]
  exact over_b (e w hw)

theorem len_push {n : ℕ} (h : Len n z) (f : X → Y) :
    Len n (push f z) := h.push f (fun _ hw => (List.length_map f).trans hw)

theorem push_comp (f : Y → Z) (g : X → Y) (z : Chain X) :
    push f (push g z) = push (f ∘ g) z := by
  apply on_words ((push f).comp (push g)) (push (f ∘ g)) _ z
  intro w
  simp

def head (x : X) : Chain X →ₗ[ℚ] Chain X := extend (fun w => b (x::w))

@[simp] theorem head_b (x : X) (w : List X) : head x (b w) = b (x::w) := eval _ _

theorem head_len {n : ℕ} (x : X) (h : Len n z) : Len (n+1) (head x z) := by
  refine h.bind (head x) ?_
  intro w hw
  rw [head_b]
  exact over_b (congrArg (· + 1) hw)

theorem push_head (f : X → Y) (x : X) (z : Chain X) :
    push f (head x z) = head (f x) (push f z) := by
  apply on_words ((push f).comp (head x)) ((head (f x)).comp (push f)) _ z
  intro w
  simp

theorem extend_head (f : List X → M) (x : X) (z : Chain X) :
    extend f (head x z) = extend (fun w => f (x::w)) z := by
  apply on_words ((extend f).comp (head x)) (extend (fun w => f (x::w))) _ z
  intro w
  simp

def faces : List X → Chain X
  | [] => 0
  | x::w => b w - head x (faces w)

def d : Chain X →ₗ[ℚ] Chain X := extend faces

@[simp] theorem d_b (w : List X) : d (b w) = faces w := eval _ _

theorem d_head (x : X) (z : Chain X) : d (head x z) = z - head x (d z) := by
  suffices e : (d.comp (head x)) z =
      ((LinearMap.id : Chain X →ₗ[ℚ] Chain X) - (head x).comp d) z by simpa using e
  refine on_words _ _ ?_ z
  intro w
  simp [faces]

theorem d_faces (w : List X) : d (faces w) = 0 := by
  induction w with
  | nil => simp [faces]
  | cons x w ih => rw [faces, map_sub, d_b, d_head, ih, map_zero, sub_zero, sub_self]

theorem dd (z : Chain X) : d (d z) = 0 := by
  apply on_words (d.comp d) (0 : Chain X →ₗ[ℚ] Chain X) _ z
  intro w
  simp [d_faces]

theorem push_faces (f : X → Y) (w : List X) :
    push f (faces w) = faces (w.map f) := by
  induction w with
  | nil => simp [faces]
  | cons x w ih => simp only [List.map_cons, faces, map_sub, push_head, push_b, ih]

theorem push_d (f : X → Y) (z : Chain X) :
    push f (d z) = d (push f z) := by
  apply on_words ((push f).comp d) (d.comp (push f)) _ z
  intro w
  simp [push_faces]

theorem over_faces (w : List X) : Over
    (fun u => u.Sublist w ∧ u.length+1 = w.length) (faces w) := by
  induction w with
  | nil => rw [faces]; exact over_zero
  | cons x w ih =>
    rw [faces]
    apply Over.sub
    · exact over_b ⟨List.Sublist.cons _ (List.Sublist.refl _), rfl⟩
    · refine ih.bind (head x) ?_
      intro u hu
      rw [head_b]
      exact over_b ⟨List.Sublist.cons_cons _ hu.1, congrArg (· + 1) hu.2⟩

end BeilinsonSoule.Bar

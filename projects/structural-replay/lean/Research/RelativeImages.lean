module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group

/-!
Extra relations under specialization, the rank of the image of an
old class space, and pointwise control of simultaneous conjugation.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.Special

section Rows

variable {k C D P R : Type} [Field k]
  [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
  [AddCommGroup P] [Module k P] [AddCommGroup R] [Module k R]
  {f : C →ₗ[k] P} {g : D →ₗ[k] R}
  {d : D →ₗ[k] C} {e : R →ₗ[k] P}
  {U : Submodule k R} {V : Submodule k P}

/-- Read the new rows on the original chains, with no choice of basis. -/
theorem rows (f : C →ₗ[k] P) (V : Submodule k P) :
    (V.comap f).map f = LinearMap.range f ⊓ V := by
  ext y
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨⟨x,rfl⟩,h⟩
  · rintro ⟨⟨x,rfl⟩,h⟩
    exact ⟨x,h,rfl⟩

/-- Deletion induces a differential between the two spaces of new rows. -/
theorem maps_rows (sq : ∀ x, f (d x) = e (g x)) (h : ∀ u ∈ U, e u ∈ V) :
    (LinearMap.range g ⊓ U).map e ≤ LinearMap.range f ⊓ V := by
  rintro _ ⟨_,⟨⟨x,rfl⟩,h'⟩,rfl⟩
  exact ⟨⟨d x,sq x⟩,h _ h'⟩

/-- A special cycle is old up to a special boundary exactly when its
old projection is hit by deletion on the new four-list rows. -/
theorem old_mod_boundary (sq : ∀ x, f (d x) = e (g x)) (x : C) :
    x ∈ LinearMap.ker f ⊔ (U.comap g).map d ↔
      f x ∈ (LinearMap.range g ⊓ U).map e := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨t,ht,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨g y,⟨⟨y,rfl⟩,hy⟩,by rw [map_add,LinearMap.mem_ker.mp ht,zero_add,sq]⟩
  · rintro ⟨_,⟨⟨y,rfl⟩,hy⟩,h⟩
    exact ⟨x - d y,LinearMap.mem_ker.mpr (by rw [map_sub,sq,h,sub_self]),
      d y,⟨y,hy,rfl⟩,sub_add_cancel _ _⟩

/-- The extra cokernel vanishes if and only if every special cycle can
be reduced to a generic cycle. No lifting of every row by itself is assumed. -/
theorem reduce_to_generic (sq : ∀ x, f (d x) = e (g x)) :
    V.comap f ≤ LinearMap.ker f ⊔ (U.comap g).map d ↔
      LinearMap.range f ⊓ V ≤ (LinearMap.range g ⊓ U).map e := by
  constructor
  · rintro h _ ⟨⟨x,rfl⟩,hx⟩
    exact (old_mod_boundary sq _).mp (h hx)
  · intro h x hx
    exact (old_mod_boundary sq _).mpr (h ⟨⟨x,rfl⟩,hx⟩)

/-- An enlargement only needs to fill the old vectors and lifts of
the new row space modulo the new boundaries. -/
theorem extend_fill (sq : ∀ x, f (d x) = e (g x))
    (W : Submodule k C) (old : LinearMap.ker f ≤ W)
    (bounds : (U.comap g).map d ≤ W) :
    V.comap f ≤ W ↔
      LinearMap.range f ⊓ V ≤ W.map f ⊔ (LinearMap.range g ⊓ U).map e := by
  constructor
  · rintro h _ ⟨⟨x,rfl⟩,hx⟩
    exact le_sup_left (a := W.map f) (show f x ∈ W.map f from ⟨x,h hx,rfl⟩)
  · intro h x hx
    obtain ⟨_,⟨y,hy,rfl⟩,u,hu,eq⟩ :=
      Submodule.mem_sup.mp (h (show f x ∈ LinearMap.range f ⊓ V from ⟨⟨x,rfl⟩,hx⟩))
    have step : x - y ∈ LinearMap.ker f ⊔ (U.comap g).map d :=
      (old_mod_boundary sq _).mpr (by rw [map_sub,← eq,add_sub_cancel_left]; exact hu)
    exact sub_add_cancel x y ▸ W.add_mem ((sup_le old bounds) step) hy

end Rows

section Finite

variable {k M ι : Type} [Field k] [AddCommGroup M] [Module k M]
  [FiniteDimensional k M]

/-- Minimize a family of subspaces in a fixed old ambient space. -/
theorem smallest [Nonempty ι] (A : ι → Submodule k M)
    (down : ∀ i j, ∃ l, A l ≤ A i ∧ A l ≤ A j) :
    ∃ i, ∀ j, A i ≤ A j := by
  classical
  have hex : ∃ n, ∃ i, Module.finrank k (A i) = n :=
    ⟨_,Classical.arbitrary ι,rfl⟩
  obtain ⟨i,hi⟩ := Nat.find_spec hex
  refine ⟨i,fun j => ?_⟩
  obtain ⟨l,hli,hlj⟩ := down i j
  have hmin := Nat.find_min' hex ⟨l,rfl⟩
  rw [← hi] at hmin
  rw [← Submodule.eq_of_le_of_finrank_le hli hmin]
  exact hlj

/-- Zero intersection is witnessed at a single stage. -/
theorem zero_stage [Nonempty ι] (A : ι → Submodule k M)
    (down : ∀ i j, ∃ l, A l ≤ A i ∧ A l ≤ A j) :
    (∃ i, A i = ⊥) ↔ ∀ x, (∀ i, x ∈ A i) → x = 0 := by
  constructor
  · rintro ⟨i,hi⟩ x hx
    simpa [hi] using hx i
  · intro h
    obtain ⟨i,hi⟩ := smallest A down
    exact ⟨i,eq_bot_iff.mpr fun x hx => by rw [h x fun j => hi j hx]; exact zero_mem _⟩

/-- A strict enlargement step at every nonzero residual is sufficient. -/
theorem descend [Nonempty ι] (A : ι → Submodule k M)
    (drop : ∀ i, A i ≠ ⊥ → ∃ j, A j < A i) : ∃ i, A i = ⊥ := by
  classical
  have hex : ∃ n, ∃ i, Module.finrank k (A i) = n :=
    ⟨_,Classical.arbitrary ι,rfl⟩
  obtain ⟨i,hi⟩ := Nat.find_spec hex
  refine ⟨i,?_⟩
  by_contra hn
  obtain ⟨j,hj⟩ := drop i hn
  have hmin := Nat.find_min' hex ⟨j,rfl⟩
  rw [← hi] at hmin
  exact hj.ne (Submodule.eq_of_le_of_finrank_le hj.le hmin)

end Finite

section Conjugation

variable {A : Type} [Group A] {ι : Type}

/-- Two lifts agree after one inner change of coordinates precisely when
their relative transporter factors through the simultaneous centralizer.
The same element must work on every entry. -/
theorem one_conjugator (P : Subgroup A) (a b : A) (v : ι → A) :
    (∃ h ∈ P, ∀ i, b * v i * b⁻¹ = h * (a * v i * a⁻¹) * h⁻¹) ↔
      ∃ h ∈ P, ∃ c ∈ Subgroup.centralizer (Set.range v), b = h * a * c := by
  constructor
  · rintro ⟨h,hh,eq⟩
    refine ⟨h,hh,(h*a)⁻¹*b,?_,by rw [← mul_assoc,mul_inv_cancel,one_mul]⟩
    rintro _ ⟨i,rfl⟩
    calc
      v i * ((h * a)⁻¹ * b) = (h*a)⁻¹ * (h*(a*v i*a⁻¹)*h⁻¹) * b := by group
      _ = _ := by rw [← eq i]; group
  · rintro ⟨h,hh,c,hc,rfl⟩
    refine ⟨h,hh,fun i => ?_⟩
    have h' : v i * c = c * v i := hc (v i) ⟨i,rfl⟩
    rw [mul_assoc (h*a) c (v i),← h']
    group

/-- Extending a word in controlled moves is valid if the previous residual
can be transported through the next letter. -/
theorem controlled_word (A : Type) [Group A] (P C : Subgroup A) (S : Set A)
    (step : ∀ a ∈ S, ∃ p ∈ P, ∃ c ∈ C, a = p*c)
    (normal : ∀ a ∈ S, ∀ p ∈ P, a*p*a⁻¹ ∈ P)
    (w : List A) (allowed : ∀ a ∈ w, a ∈ S) :
    ∃ p ∈ P, ∃ c ∈ C, w.prod = p*c := by
  induction w with
  | nil => exact ⟨1,P.one_mem,1,C.one_mem,by simp⟩
  | cons a t ih =>
    have ha := allowed a List.mem_cons_self
    obtain ⟨p,hp,c,hc,et⟩ := ih (fun x hx => allowed _ (List.mem_cons_of_mem _ hx))
    obtain ⟨q,hq,d,hd,ea⟩ := step a ha
    refine ⟨a*p*a⁻¹*q,P.mul_mem (normal a ha p hp) hq,d*c,C.mul_mem hd hc,?_⟩
    rw [List.prod_cons,et,ea]
    group

end Conjugation

end BeilinsonSoule.Special

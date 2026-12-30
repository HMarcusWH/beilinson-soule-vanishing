module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Abel

/-!
The top edge map for a star, the crossed third differential and the
effect of ordinary split products. The scalar field is arbitrary.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.Star

variable {k C F L R : Type} [Field k]
  [AddCommGroup C] [Module k C] [AddCommGroup F] [Module k F]
  [AddCommGroup L] [Module k L] [AddCommGroup R] [Module k R]

section Incidence

variable (face : C →ₗ[k] F) (left : C →ₗ[k] L) (right : C →ₗ[k] R)

/-- Top differential of the ordinary orbit cylinders. There are no
chains above it and no vertex terms in this degree. -/
def top : C →ₗ[k] F × L × R := face.prod ((-left).prod right)

def cycles : Submodule k C :=
  LinearMap.ker face ⊓ LinearMap.ker left ⊓ LinearMap.ker right

theorem mem_cycles (c : C) :
    c ∈ cycles face left right ↔ face c = 0 ∧ left c = 0 ∧ right c = 0 := by
  simp only [cycles, Submodule.mem_inf, LinearMap.mem_ker, and_assoc]

theorem top_ker : LinearMap.ker (top face left right) = cycles face left right := by
  ext c
  simp [mem_cycles, top]

variable {B : Type} [AddCommGroup B] [Module k B]
  (proj : B →ₗ[k] C) (swap : B →ₗ[k] B)

def mark : B →ₗ[k] C := proj.comp swap - proj

theorem marked_iff (hface : ∀ b, face (proj b) = 0)
    (internal : ∀ b, right (proj (swap b)) = right (proj b)) (b : B) :
    mark proj swap b ∈ cycles face left right ↔ left (proj (swap b)) = left (proj b) := by
  simp [mem_cycles,mark,hface,internal,sub_eq_zero]

/-- Passing to the quotient by orbit-level split products needs no lift
of the individual products to the original groups. -/
theorem remove (S : Submodule k C) (D : C →ₗ[k] F)
    (hS : S ≤ LinearMap.ker D) :
    ∃ f : (C ⧸ S) →ₗ[k] F, ∀ c, f (Submodule.Quotient.mk c) = D c := by
  exact ⟨S.liftQ D hS, fun _ => rfl⟩

theorem through_split (S : Submodule k C) (D : C →ₗ[k] F)
    (hS : S ≤ LinearMap.ker D) (c : B →ₗ[k] C) (g : B →ₗ[k] R)
    (detect : ∀ b, D (c b) = 0 → g b = 0) :
    ∃ f : (B ⧸ S.comap c) →ₗ[k] R, ∀ b, f (Submodule.Quotient.mk b) = g b := by
  apply remove
  intro b hb
  exact detect b (hS hb)

theorem product_zero {J X Y : Type}
    [AddCommGroup J] [Module k J] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y]
    (D : C →ₗ[k] F) (incl : J →ₗ[k] C) (p : J →ₗ[k] X) (q : J →ₗ[k] Y)
    (a : X →ₗ[k] F) (b : Y →ₗ[k] F)
    (split : ∀ z, D (incl z) = a (p z) + b (q z))
    (h : ∀ z, p z = 0) (h' : ∀ z, q z = 0) :
    LinearMap.range incl ≤ LinearMap.ker D := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker,split,h,h',map_zero,map_zero,add_zero]

end Incidence

section Differential

variable {V M T N : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup M] [Module k M] [AddCommGroup T] [Module k T]
    [AddCommGroup N] [Module k N]

/-- A differential with two components. Its image dies under
augmentation and the pure part injects there. Hence the mixed
component detects its whole image. -/
theorem mixed_detects (d : V →ₗ[k] M × T) (aug : (M × T) →ₗ[k] N)
    (ha : ∀ z, aug (d z) = 0)
    (hp : ∀ x, aug (x,0) = 0 → x = 0)
    {z : V} (h : (d z).2 = 0) : d z = 0 := by
  refine Prod.ext (hp _ ?_) h
  rw [← h]
  exact ha z

/-- After crossing, injectivity on the second component suffices.
Nothing is assumed about the map on the first component. -/
theorem crossed {W : Type} [AddCommGroup W] [Module k W]
    (d : V →ₗ[k] M × T) (e : W →ₗ[k] L × R)
    (a : (M × T) →ₗ[k] L × R) (u : V →ₗ[k] W)
    (lift : Function.Surjective u)
    (comm : ∀ x, e (u x) = a (d x))
    (large : ∀ t, (a t).2 = 0 → t.2 = 0)
    (small : ∀ x, (d x).2 = 0 → d x = 0)
    {w : W} (hw : (e w).2 = 0) :
    e w = 0 ∧ ∃ x, u x = w ∧ d x = 0 := by
  obtain ⟨x,rfl⟩ := lift w
  rw [comm] at hw
  have hx := small x (large _ hw)
  exact ⟨by rw [comm,hx,map_zero], x,rfl,hx⟩

end Differential

section Square

variable {S T : Type}
    [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]

/-- Kill the entire symmetric-square coordinate without changing the
primitive component. -/
theorem remove_square (g : C →ₗ[k] S) (f : C →ₗ[k] T)
    (A : Submodule k C)
    (lift : ∀ s, ∃ c ∈ A, g c = s ∧ f c = 0)
    (c : C) : ∃ c', c-c' ∈ A ∧ g c' = 0 ∧ f c' = f c := by
  obtain ⟨x,hx,hg,hf⟩ := lift (g c)
  exact ⟨c-x, by rwa [sub_sub_cancel], by rw [map_sub,hg,sub_self],
    by rw [map_sub,hf,sub_zero]⟩

theorem onto_kernel (g : C →ₗ[k] S) (f : C →ₗ[k] T)
    (A : Submodule k C)
    (lift : ∀ s, ∃ c ∈ A, g c = s ∧ f c = 0)
    (surj : Function.Surjective f) :
    Function.Surjective (f.comp (LinearMap.ker g).subtype) := by
  intro t
  obtain ⟨c,rfl⟩ := surj t
  obtain ⟨y,_,hy,hf⟩ := remove_square g f A lift c
  exact ⟨⟨y,hy⟩,hf⟩

end Square

section Subdivision

variable {X T : Type} [AddCommGroup T]

def boundary (edge : X → X → T) (a b c : X) :=
  edge b c - edge a c + edge a b

/-- Correct the b=3 case without invoking a four-vector simplex. -/
theorem replace_triangle (edge : X → X → T) (c x y w : X) :
    boundary edge c x y =
      boundary edge w x y - boundary edge w c y + boundary edge w c x := by
  unfold boundary
  abel

/-- Coning two edges through a defective pair leaves one rectangle. -/
theorem two_links (edge : X → X → T) (c v a b : X) :
    boundary edge c v a - boundary edge c v b =
      (edge v a - edge c a) - (edge v b - edge c b) := by
  unfold boundary
  abel

end Subdivision

end BeilinsonSoule.Star
